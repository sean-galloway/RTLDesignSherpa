module mc_global_timers (
	mc_clk,
	mc_rst_n,
	t_faw_i,
	t_rrd_i,
	t_wtr_global_i,
	t_rtw_i,
	t_ccd_i,
	evt_act_i,
	evt_act_rank_i,
	evt_rd_i,
	evt_wr_i,
	t_ccd_l_i,
	t_ccd_s_i,
	t_rrd_l_i,
	t_rrd_s_i,
	evt_act_bg_i,
	evt_col_bg_i,
	cand_rank_i,
	cand_bg_i,
	tfaw_window_ok_o,
	trrd_window_ok_o,
	twtr_global_ok_o,
	trtw_window_ok_o,
	tccd_window_ok_o,
	tccd_l_window_ok_o,
	tccd_s_window_ok_o,
	trrd_l_window_ok_o,
	trrd_s_window_ok_o,
	obs_faw_nz_o,
	obs_trrd_nz_o,
	obs_twtr_nz_o,
	obs_trtw_nz_o,
	obs_tccd_nz_o
);
	reg _sv2v_0;
	parameter signed [31:0] NUM_RANKS = 1;
	parameter signed [31:0] NUM_BANKS = 8;
	parameter signed [31:0] RKW = (NUM_RANKS > 1 ? $clog2(NUM_RANKS) : 1);
	parameter signed [31:0] BKW = $clog2(NUM_BANKS);
	parameter signed [31:0] NUM_BG = 4;
	parameter signed [31:0] BGW = 2;
	parameter [0:0] HAS_LS_PAIRS = 0;
	input wire mc_clk;
	input wire mc_rst_n;
	input wire [7:0] t_faw_i;
	input wire [7:0] t_rrd_i;
	input wire [7:0] t_wtr_global_i;
	input wire [7:0] t_rtw_i;
	input wire [7:0] t_ccd_i;
	input wire evt_act_i;
	input wire [RKW - 1:0] evt_act_rank_i;
	input wire evt_rd_i;
	input wire evt_wr_i;
	input wire [7:0] t_ccd_l_i;
	input wire [7:0] t_ccd_s_i;
	input wire [7:0] t_rrd_l_i;
	input wire [7:0] t_rrd_s_i;
	input wire [BGW - 1:0] evt_act_bg_i;
	input wire [BGW - 1:0] evt_col_bg_i;
	input wire [RKW - 1:0] cand_rank_i;
	input wire [BGW - 1:0] cand_bg_i;
	output reg [NUM_RANKS - 1:0] tfaw_window_ok_o;
	output reg [NUM_RANKS - 1:0] trrd_window_ok_o;
	output reg twtr_global_ok_o;
	output reg trtw_window_ok_o;
	output reg tccd_window_ok_o;
	output wire tccd_l_window_ok_o;
	output wire tccd_s_window_ok_o;
	output wire trrd_l_window_ok_o;
	output wire trrd_s_window_ok_o;
	output reg [NUM_RANKS - 1:0] obs_faw_nz_o;
	output reg [NUM_RANKS - 1:0] obs_trrd_nz_o;
	output reg obs_twtr_nz_o;
	output reg obs_trtw_nz_o;
	output reg obs_tccd_nz_o;
	reg [((NUM_RANKS * 4) * 8) - 1:0] r_faw_slots;
	reg [(NUM_RANKS * 8) - 1:0] r_trrd_cnt;
	reg [7:0] r_twtr_cnt;
	reg [7:0] r_trtw_cnt;
	reg [7:0] r_tccd_cnt;
	function automatic [1:0] f_argmin4;
		input reg [31:0] v;
		input reg [3:0] excl;
		reg [8:0] k0;
		reg [8:0] k1;
		reg [8:0] k2;
		reg [8:0] k3;
		reg [8:0] m01;
		reg [8:0] m23;
		reg [1:0] i01;
		reg [1:0] i23;
		reg [1:0] win;
		begin
			k0 = {excl[0], v[0+:8]};
			k1 = {excl[1], v[8+:8]};
			k2 = {excl[2], v[16+:8]};
			k3 = {excl[3], v[24+:8]};
			if (k1 < k0) begin
				i01 = 2'd1;
				m01 = k1;
			end
			else begin
				i01 = 2'd0;
				m01 = k0;
			end
			if (k3 < k2) begin
				i23 = 2'd3;
				m23 = k3;
			end
			else begin
				i23 = 2'd2;
				m23 = k2;
			end
			win = (m23 < m01 ? i23 : i01);
			f_argmin4 = ((m23 < m01 ? m23 : m01) >= 9'h0ff ? 2'd0 : win);
		end
	endfunction
	reg [(NUM_RANKS * 2) - 1:0] r_slot_pick;
	reg [(NUM_RANKS * 2) - 1:0] w_pick_all;
	reg [(NUM_RANKS * 2) - 1:0] w_pick_other;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_1
			reg [31:0] k;
			for (k = 0; k < NUM_RANKS; k = k + 1)
				begin
					w_pick_all[k * 2+:2] = f_argmin4(r_faw_slots[8 * (k * 4)+:32], 4'b0000);
					w_pick_other[k * 2+:2] = f_argmin4(r_faw_slots[8 * (k * 4)+:32], 4'b0001 << r_slot_pick[k * 2+:2]);
				end
		end
	end
	reg [NUM_RANKS - 1:0] w_act_rank;
	wire w_evt_col;
	function automatic [RKW - 1:0] sv2v_cast_6B7F8;
		input reg [RKW - 1:0] inp;
		sv2v_cast_6B7F8 = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_2
			reg [31:0] k;
			for (k = 0; k < NUM_RANKS; k = k + 1)
				w_act_rank[k] = evt_act_i && (sv2v_cast_6B7F8(k) == evt_act_rank_i);
		end
	end
	assign w_evt_col = evt_rd_i || evt_wr_i;
	reg [((NUM_RANKS * 4) * 8) - 1:0] w_faw_nxt;
	reg [(NUM_RANKS * 8) - 1:0] w_trrd_nxt;
	reg [7:0] w_twtr_nxt;
	reg [7:0] w_trtw_nxt;
	reg [7:0] w_tccd_nxt;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_3
			reg [31:0] k;
			for (k = 0; k < NUM_RANKS; k = k + 1)
				begin
					begin : sv2v_autoblock_4
						reg [31:0] i;
						for (i = 0; i < 4; i = i + 1)
							w_faw_nxt[((k * 4) + i) * 8+:8] = (r_faw_slots[((k * 4) + i) * 8+:8] > 8'd0 ? r_faw_slots[((k * 4) + i) * 8+:8] - 8'd1 : 8'd0);
					end
					if (w_act_rank[k])
						w_faw_nxt[((k * 4) + r_slot_pick[k * 2+:2]) * 8+:8] = t_faw_i;
					w_trrd_nxt[k * 8+:8] = (w_act_rank[k] ? t_rrd_i : (r_trrd_cnt[k * 8+:8] > 8'd0 ? r_trrd_cnt[k * 8+:8] - 8'd1 : 8'd0));
				end
		end
		w_twtr_nxt = (evt_wr_i ? t_wtr_global_i : (r_twtr_cnt > 8'd0 ? r_twtr_cnt - 8'd1 : 8'd0));
		w_trtw_nxt = (evt_rd_i ? t_rtw_i : (r_trtw_cnt > 8'd0 ? r_trtw_cnt - 8'd1 : 8'd0));
		w_tccd_nxt = (w_evt_col ? t_ccd_i : (r_tccd_cnt > 8'd0 ? r_tccd_cnt - 8'd1 : 8'd0));
	end
	always @(posedge mc_clk or negedge mc_rst_n)
		if (!mc_rst_n) begin
			r_faw_slots <= 1'sb0;
			r_slot_pick <= 1'sb0;
			r_trrd_cnt <= 1'sb0;
			r_twtr_cnt <= 8'd0;
			r_trtw_cnt <= 8'd0;
			r_tccd_cnt <= 8'd0;
		end
		else begin
			r_faw_slots <= w_faw_nxt;
			begin : sv2v_autoblock_5
				reg [31:0] k;
				for (k = 0; k < NUM_RANKS; k = k + 1)
					r_slot_pick[k * 2+:2] <= (w_act_rank[k] ? w_pick_other[k * 2+:2] : w_pick_all[k * 2+:2]);
			end
			r_trrd_cnt <= w_trrd_nxt;
			r_twtr_cnt <= w_twtr_nxt;
			r_trtw_cnt <= w_trtw_nxt;
			r_tccd_cnt <= w_tccd_nxt;
		end
	reg [NUM_RANKS - 1:0] w_tfaw_ok_nxt;
	reg [NUM_RANKS - 1:0] w_trrd_ok_nxt;
	reg w_twtr_ok_nxt;
	reg w_trtw_ok_nxt;
	reg w_tccd_ok_nxt;
	function automatic [1:0] sv2v_cast_2;
		input reg [1:0] inp;
		sv2v_cast_2 = inp;
	endfunction
	always @(*) begin : sv2v_autoblock_6
		reg any_free_all;
		reg any_free_other;
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_7
			reg [31:0] k;
			for (k = 0; k < NUM_RANKS; k = k + 1)
				begin
					any_free_all = 1'b0;
					any_free_other = 1'b0;
					begin : sv2v_autoblock_8
						reg [31:0] i;
						for (i = 0; i < 4; i = i + 1)
							if (r_faw_slots[((k * 4) + i) * 8+:8] <= 8'd2) begin
								any_free_all = 1'b1;
								if (sv2v_cast_2(i) != r_slot_pick[k * 2+:2])
									any_free_other = 1'b1;
							end
					end
					w_tfaw_ok_nxt[k] = (w_act_rank[k] ? any_free_other || (t_faw_i <= 8'd1) : any_free_all);
					w_trrd_ok_nxt[k] = (w_act_rank[k] ? t_rrd_i <= 8'd1 : r_trrd_cnt[k * 8+:8] <= 8'd2);
				end
		end
		w_twtr_ok_nxt = (evt_wr_i ? t_wtr_global_i <= 8'd1 : r_twtr_cnt <= 8'd2);
		w_trtw_ok_nxt = (evt_rd_i ? t_rtw_i <= 8'd1 : r_trtw_cnt <= 8'd2);
		w_tccd_ok_nxt = (w_evt_col ? t_ccd_i <= 8'd1 : r_tccd_cnt <= 8'd2);
	end
	reg [NUM_RANKS - 1:0] w_tfaw_ok;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_9
			reg [31:0] k;
			for (k = 0; k < NUM_RANKS; k = k + 1)
				begin
					w_tfaw_ok[k] = 1'b0;
					begin : sv2v_autoblock_10
						reg [31:0] i;
						for (i = 0; i < 4; i = i + 1)
							if (r_faw_slots[((k * 4) + i) * 8+:8] <= 8'd1)
								w_tfaw_ok[k] = 1'b1;
					end
				end
		end
	end
	always @(posedge mc_clk or negedge mc_rst_n)
		if (!mc_rst_n) begin
			tfaw_window_ok_o <= 1'sb1;
			trrd_window_ok_o <= 1'sb1;
			twtr_global_ok_o <= 1'b1;
			trtw_window_ok_o <= 1'b1;
			tccd_window_ok_o <= 1'b1;
		end
		else begin
			tfaw_window_ok_o <= w_tfaw_ok_nxt;
			trrd_window_ok_o <= w_trrd_ok_nxt;
			twtr_global_ok_o <= w_twtr_ok_nxt;
			trtw_window_ok_o <= w_trtw_ok_nxt;
			tccd_window_ok_o <= w_tccd_ok_nxt;
		end
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_11
			reg [31:0] k;
			for (k = 0; k < NUM_RANKS; k = k + 1)
				begin
					obs_faw_nz_o[k] = !w_tfaw_ok[k];
					obs_trrd_nz_o[k] = r_trrd_cnt[k * 8+:8] > 8'd1;
				end
		end
		obs_twtr_nz_o = r_twtr_cnt > 8'd1;
		obs_trtw_nz_o = r_trtw_cnt > 8'd1;
		obs_tccd_nz_o = r_tccd_cnt > 8'd1;
	end
	function automatic [BGW - 1:0] sv2v_cast_9F7A4;
		input reg [BGW - 1:0] inp;
		sv2v_cast_9F7A4 = inp;
	endfunction
	generate
		if (HAS_LS_PAIRS) begin : g_ls_pairs
			reg [(NUM_BG * 8) - 1:0] r_tccd_g_cnt;
			reg [7:0] r_tccd_any_cnt;
			reg [((NUM_RANKS * NUM_BG) * 8) - 1:0] r_trrd_g_cnt;
			reg [(NUM_RANKS * 8) - 1:0] r_trrd_any_cnt;
			reg [(NUM_BG * 8) - 1:0] w_tccd_g_nxt;
			reg [7:0] w_tccd_any_nxt;
			reg [((NUM_RANKS * NUM_BG) * 8) - 1:0] w_trrd_g_nxt;
			reg [(NUM_RANKS * 8) - 1:0] w_trrd_any_nxt;
			always @(*) begin
				if (_sv2v_0)
					;
				begin : sv2v_autoblock_12
					reg [31:0] g;
					for (g = 0; g < NUM_BG; g = g + 1)
						w_tccd_g_nxt[g * 8+:8] = (w_evt_col && (sv2v_cast_9F7A4(g) == evt_col_bg_i) ? t_ccd_l_i : (r_tccd_g_cnt[g * 8+:8] > 8'd0 ? r_tccd_g_cnt[g * 8+:8] - 8'd1 : 8'd0));
				end
				w_tccd_any_nxt = (w_evt_col ? t_ccd_s_i : (r_tccd_any_cnt > 8'd0 ? r_tccd_any_cnt - 8'd1 : 8'd0));
				begin : sv2v_autoblock_13
					reg [31:0] k;
					for (k = 0; k < NUM_RANKS; k = k + 1)
						begin
							begin : sv2v_autoblock_14
								reg [31:0] g;
								for (g = 0; g < NUM_BG; g = g + 1)
									w_trrd_g_nxt[((k * NUM_BG) + g) * 8+:8] = (w_act_rank[k] && (sv2v_cast_9F7A4(g) == evt_act_bg_i) ? t_rrd_l_i : (r_trrd_g_cnt[((k * NUM_BG) + g) * 8+:8] > 8'd0 ? r_trrd_g_cnt[((k * NUM_BG) + g) * 8+:8] - 8'd1 : 8'd0));
							end
							w_trrd_any_nxt[k * 8+:8] = (w_act_rank[k] ? t_rrd_s_i : (r_trrd_any_cnt[k * 8+:8] > 8'd0 ? r_trrd_any_cnt[k * 8+:8] - 8'd1 : 8'd0));
						end
				end
			end
			always @(posedge mc_clk or negedge mc_rst_n)
				if (!mc_rst_n) begin
					r_tccd_g_cnt <= 1'sb0;
					r_tccd_any_cnt <= 8'd0;
					r_trrd_g_cnt <= 1'sb0;
					r_trrd_any_cnt <= 1'sb0;
				end
				else begin
					r_tccd_g_cnt <= w_tccd_g_nxt;
					r_tccd_any_cnt <= w_tccd_any_nxt;
					r_trrd_g_cnt <= w_trrd_g_nxt;
					r_trrd_any_cnt <= w_trrd_any_nxt;
				end
			assign tccd_l_window_ok_o = r_tccd_g_cnt[cand_bg_i * 8+:8] <= 8'd1;
			assign tccd_s_window_ok_o = r_tccd_any_cnt <= 8'd1;
			assign trrd_l_window_ok_o = r_trrd_g_cnt[((cand_rank_i * NUM_BG) + cand_bg_i) * 8+:8] <= 8'd1;
			assign trrd_s_window_ok_o = r_trrd_any_cnt[cand_rank_i * 8+:8] <= 8'd1;
		end
		else begin : g_no_ls_pairs
			assign tccd_l_window_ok_o = 1'b1;
			assign tccd_s_window_ok_o = 1'b1;
			assign trrd_l_window_ok_o = 1'b1;
			assign trrd_s_window_ok_o = 1'b1;
		end
	endgenerate
	initial _sv2v_0 = 0;
endmodule
module mc_row_lane (
	aclk,
	aresetn,
	en_i,
	act_req_i,
	pre_req_i,
	col_pend_i,
	ride_wr_i,
	load_en_i,
	aged_i,
	below_i,
	upd_i,
	bank_row_active_i,
	bank_act_ready_i,
	bank_pre_ready_i,
	closing_i,
	tfaw_ok_i,
	trrd_ok_i,
	rfc_busy_i,
	core_ok_i,
	core_fire_i,
	ride_any_o,
	ride_act_o,
	ride_pre_o,
	load_o,
	pick_onehot_o,
	pick_pair_o,
	pick_act_o,
	vld_o,
	pair_o,
	bank_o,
	act_o,
	fire_o,
	act_fire_o,
	pre_fire_o,
	hold_o
);
	reg _sv2v_0;
	parameter signed [31:0] NUM_BANKS = 8;
	parameter [0:0] ACT_SAME_DIR = 1'b0;
	localparam signed [31:0] NPAIR = 2 * NUM_BANKS;
	localparam signed [31:0] PAIRW = (NPAIR > 1 ? $clog2(NPAIR) : 1);
	localparam signed [31:0] BKW = (NUM_BANKS > 1 ? $clog2(NUM_BANKS) : 1);
	input wire aclk;
	input wire aresetn;
	input wire en_i;
	input wire [NPAIR - 1:0] act_req_i;
	input wire [NPAIR - 1:0] pre_req_i;
	input wire [NPAIR - 1:0] col_pend_i;
	input wire ride_wr_i;
	input wire load_en_i;
	input wire [NPAIR - 1:0] aged_i;
	input wire [NPAIR - 1:0] below_i;
	input wire upd_i;
	input wire [NUM_BANKS - 1:0] bank_row_active_i;
	input wire [NUM_BANKS - 1:0] bank_act_ready_i;
	input wire [NUM_BANKS - 1:0] bank_pre_ready_i;
	input wire [NUM_BANKS - 1:0] closing_i;
	input wire tfaw_ok_i;
	input wire trrd_ok_i;
	input wire rfc_busy_i;
	input wire core_ok_i;
	input wire core_fire_i;
	output wire ride_any_o;
	output wire ride_act_o;
	output wire ride_pre_o;
	output wire load_o;
	output wire [NPAIR - 1:0] pick_onehot_o;
	output reg [PAIRW - 1:0] pick_pair_o;
	output wire pick_act_o;
	output wire vld_o;
	output wire [PAIRW - 1:0] pair_o;
	output wire [BKW - 1:0] bank_o;
	output wire act_o;
	output wire fire_o;
	output wire act_fire_o;
	output wire pre_fire_o;
	output wire hold_o;
	function automatic [NPAIR - 1:0] lsb_onehot;
		input reg [NPAIR - 1:0] v;
		reg [NPAIR - 1:0] o;
		begin
			begin : sv2v_autoblock_1
				reg signed [31:0] i;
				for (i = 0; i < NPAIR; i = i + 1)
					begin
						o[i] = v[i];
						begin : sv2v_autoblock_2
							reg signed [31:0] j;
							for (j = 0; j < i; j = j + 1)
								o[i] = o[i] & ~v[j];
						end
					end
			end
			lsb_onehot = o;
		end
	endfunction
	function automatic [NPAIR - 1:0] rr_onehot;
		input reg [NPAIR - 1:0] s;
		input reg [NPAIR - 1:0] aged;
		input reg [NPAIR - 1:0] below;
		reg [NPAIR - 1:0] sa;
		reg [NPAIR - 1:0] sau;
		reg [NPAIR - 1:0] su;
		begin
			sa = s & aged;
			sau = sa & ~below;
			su = s & ~below;
			if (|sa)
				rr_onehot = (|sau ? lsb_onehot(sau) : lsb_onehot(sa));
			else
				rr_onehot = (|su ? lsb_onehot(su) : lsb_onehot(s));
		end
	endfunction
	reg [NUM_BANKS - 1:0] w_bank_busy;
	reg [NPAIR - 1:0] w_act_cand;
	reg [NPAIR - 1:0] w_pre_cand;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_3
			reg signed [31:0] b;
			for (b = 0; b < NUM_BANKS; b = b + 1)
				w_bank_busy[b] = col_pend_i[2 * b] || col_pend_i[(2 * b) + 1];
		end
		begin : sv2v_autoblock_4
			reg signed [31:0] p;
			for (p = 0; p < NPAIR; p = p + 1)
				begin
					w_act_cand[p] = (act_req_i[p] && !w_bank_busy[p >> 1]) && (!ACT_SAME_DIR || (p[0] == ride_wr_i));
					w_pre_cand[p] = (pre_req_i[p] && !w_bank_busy[p >> 1]) && (p[0] == ride_wr_i);
				end
		end
	end
	assign ride_any_o = en_i && |(w_act_cand | w_pre_cand);
	assign ride_act_o = en_i && |w_act_cand;
	assign ride_pre_o = en_i && |w_pre_cand;
	wire [NPAIR - 1:0] w_sel;
	wire w_pick_act;
	assign w_pick_act = |w_act_cand;
	assign w_sel = (w_pick_act ? w_act_cand : w_pre_cand);
	assign pick_onehot_o = rr_onehot(w_sel, aged_i, below_i);
	function automatic signed [PAIRW - 1:0] sv2v_cast_7469D_signed;
		input reg signed [PAIRW - 1:0] inp;
		sv2v_cast_7469D_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		pick_pair_o = 1'sb0;
		begin : sv2v_autoblock_5
			reg signed [31:0] p;
			for (p = 0; p < NPAIR; p = p + 1)
				if (pick_onehot_o[p])
					pick_pair_o = pick_pair_o | sv2v_cast_7469D_signed(p);
		end
	end
	assign pick_act_o = w_pick_act;
	assign load_o = load_en_i && |w_sel;
	reg r_vld;
	reg r_act;
	reg [PAIRW - 1:0] r_pair;
	always @(posedge aclk or negedge aresetn)
		if (!aresetn) begin
			r_vld <= 1'b0;
			r_act <= 1'b0;
			r_pair <= 1'sb0;
		end
		else if (hold_o)
			r_vld <= 1'b1;
		else if (upd_i) begin
			r_vld <= load_o;
			r_pair <= pick_pair_o;
			r_act <= w_pick_act;
		end
		else
			r_vld <= 1'b0;
	assign vld_o = r_vld;
	assign pair_o = r_pair;
	function automatic [BKW - 1:0] sv2v_cast_1D528;
		input reg [BKW - 1:0] inp;
		sv2v_cast_1D528 = inp;
	endfunction
	assign bank_o = sv2v_cast_1D528(r_pair >> 1);
	assign act_o = r_act;
	reg w_state_ok;
	reg w_timer_ok;
	reg w_ok;
	always @(*) begin
		if (_sv2v_0)
			;
		w_state_ok = (r_act ? !bank_row_active_i[bank_o] : bank_row_active_i[bank_o]);
		w_timer_ok = (r_act ? (bank_act_ready_i[bank_o] && tfaw_ok_i) && trrd_ok_i : bank_pre_ready_i[bank_o]);
		w_ok = ((r_vld && w_state_ok) && !(r_act && rfc_busy_i)) && core_ok_i;
	end
	assign fire_o = (w_ok && w_timer_ok) && core_fire_i;
	assign act_fire_o = fire_o && r_act;
	assign pre_fire_o = fire_o && !r_act;
	assign hold_o = (((r_vld && !fire_o) && core_ok_i) && !(r_act && rfc_busy_i)) && (r_act ? !bank_row_active_i[bank_o] || closing_i[bank_o] : bank_row_active_i[bank_o]);
	initial _sv2v_0 = 0;
endmodule
module mc_cmd_arb_frfcfs (
	aclk,
	aresetn,
	page_policy_i,
	dual_issue_en_i,
	sched_order_mode_i,
	sched_row_sel_i,
	sched_col_sel_i,
	sched_access_pref_i,
	sched_wr_high_wm_i,
	sched_wr_batch_max_i,
	sched_wr_low_wm_i,
	sched_prio_sub_i,
	sched_qos_en_i,
	rd_sch_qos_i,
	wr_sch_qos_i,
	rd_sch_age_exceed_i,
	wr_sch_age_exceed_i,
	rd_sch_head_rel_i,
	wr_sch_head_rel_i,
	ap_mode_en_i,
	ap_close_i,
	timeout_pre_req_i,
	timeout_pre_bank_i,
	init_done_i,
	init_cmd_valid_i,
	init_cmd_op_i,
	init_cmd_bank_i,
	init_cmd_row_i,
	refresh_req_i,
	refresh_drain_i,
	refresh_kind_i,
	refresh_bank_i,
	refresh_grant_o,
	t_rfc_i,
	t_rfc_pb_i,
	zq_req_i,
	zq_grant_o,
	t_zqcs_i,
	maint_req_i,
	maint_grant_o,
	maint_op_i,
	maint_bank_i,
	maint_row_i,
	maint_col_i,
	maint_extra_i,
	maint_busy_i,
	bank_act_ready_i,
	bank_rdwr_ready_i,
	bank_pre_ready_i,
	bank_act_ready_la_i,
	bank_rdwr_ready_la_i,
	bank_pre_ready_la_i,
	bank_row_active_i,
	bank_open_row_i,
	tfaw_ok_i,
	trrd_ok_i,
	twtr_ok_i,
	trtw_ok_i,
	tccd_ok_i,
	tccd_l_ok_i,
	trrd_l_ok_i,
	pick_group_o,
	t_ccd_i,
	wr_sch_valid_i,
	wr_sch_bank_i,
	wr_sch_row_i,
	wr_sch_col_i,
	wr_sch_older_i,
	wr_sch_pend_i,
	drain_close_ok_i,
	wr_commit_ready_i,
	wr_commit_valid_o,
	wr_commit_slot_o,
	rd_sch_valid_i,
	rd_sch_bank_i,
	rd_sch_row_i,
	rd_sch_col_i,
	rd_sch_older_i,
	rd_sch_pend_i,
	rd_sch_hit_i,
	wr_sch_hit_i,
	rd_issue_ready_i,
	rd_issue_valid_o,
	rd_issue_slot_o,
	evt_act_o,
	evt_rd_o,
	evt_wr_o,
	evt_pre_o,
	evt_ap_o,
	evt_rank_o,
	evt_bank_o,
	evt_row_o,
	cmd_valid_o,
	cmd_timeout_pre_o,
	cmd_ready_i,
	cmd_op_o,
	cmd_rank_o,
	cmd_bank_o,
	cmd_row_o,
	cmd_col_o,
	cmd_ap_o,
	cmd_extra_o,
	row2_act_o,
	row2_pre_o,
	row2_bank_o,
	row2_row_o,
	stall_bp_o,
	stall_refresh_o,
	stall_turnaround_o,
	stall_tccd_o,
	stall_actlimit_o,
	stall_banktimer_o,
	stall_noreq_o,
	stall_zq_o
);
	reg _sv2v_0;
	parameter signed [31:0] NUM_RANKS = 1;
	parameter signed [31:0] NUM_BANKS = 8;
	parameter signed [31:0] NUM_BG = 1;
	parameter signed [31:0] ROW_WIDTH = 14;
	parameter signed [31:0] COL_WIDTH = 10;
	parameter signed [31:0] AXI_ID_WIDTH = 8;
	parameter signed [31:0] NUM_ENTRIES = 8;
	parameter signed [31:0] AGE_WIDTH = 16;
	parameter [0:0] HAS_ZQ = 1'b0;
	parameter [0:0] CLOSE_ON_DRAIN = 1'b1;
	parameter [0:0] PREPICK_AP_LAST = 1'b1;
	parameter [0:0] AP_NEXT_ROW_EARLY = 1'b0;
	parameter [0:0] ROW_HIT_HELD = 1'b0;
	parameter [0:0] AP_GUARD_SAME_ROW = 1'b0;
	parameter [0:0] PRE_EARLY = 1'b0;
	parameter [0:0] AP_ON_CONFLICT = 1'b0;
	parameter [0:0] ANRE_LANE = 1'b0;
	parameter [0:0] REF_EARLY = 1'b0;
	parameter [0:0] PRE_HOLD_HIT = 1'b0;
	parameter [0:0] AP_DRAIN_OPEN = 1'b0;
	parameter [0:0] RD_PRIO = 1'b0;
	parameter signed [31:0] RD_PRIO_WR_STARVE = 512;
	parameter signed [31:0] RD_PRIO_WR_BURST = 128;
	parameter signed [31:0] RD_PRIO_IDLE = 32;
	parameter signed [31:0] MAINT_EXTRA_WIDTH = 1;
	parameter [0:0] RUNTIME_PICK_MODES = 1'b1;
	parameter [0:0] DUAL_ISSUE = 1'b0;
	parameter signed [31:0] RKW = (NUM_RANKS > 1 ? $clog2(NUM_RANKS) : 1);
	parameter signed [31:0] BKW = $clog2(NUM_BANKS);
	parameter signed [31:0] PTRW = (NUM_ENTRIES > 1 ? $clog2(NUM_ENTRIES) : 1);
	parameter signed [31:0] IW = AXI_ID_WIDTH;
	parameter signed [31:0] BGW_EFF = (NUM_BG > 1 ? $clog2(NUM_BG) : 1);
	input wire aclk;
	input wire aresetn;
	input wire [1:0] page_policy_i;
	input wire dual_issue_en_i;
	input wire [1:0] sched_order_mode_i;
	input wire [1:0] sched_row_sel_i;
	input wire [1:0] sched_col_sel_i;
	input wire [1:0] sched_access_pref_i;
	input wire [7:0] sched_wr_high_wm_i;
	input wire [7:0] sched_wr_batch_max_i;
	input wire [7:0] sched_wr_low_wm_i;
	input wire [1:0] sched_prio_sub_i;
	input wire sched_qos_en_i;
	input wire [(NUM_ENTRIES * 4) - 1:0] rd_sch_qos_i;
	input wire [(NUM_ENTRIES * 4) - 1:0] wr_sch_qos_i;
	input wire [NUM_ENTRIES - 1:0] rd_sch_age_exceed_i;
	input wire [NUM_ENTRIES - 1:0] wr_sch_age_exceed_i;
	input wire [AGE_WIDTH - 1:0] rd_sch_head_rel_i;
	input wire [AGE_WIDTH - 1:0] wr_sch_head_rel_i;
	input wire ap_mode_en_i;
	input wire [NUM_BANKS - 1:0] ap_close_i;
	input wire timeout_pre_req_i;
	input wire [BKW - 1:0] timeout_pre_bank_i;
	input wire init_done_i;
	input wire init_cmd_valid_i;
	input wire [4:0] init_cmd_op_i;
	input wire [BKW - 1:0] init_cmd_bank_i;
	input wire [ROW_WIDTH - 1:0] init_cmd_row_i;
	input wire refresh_req_i;
	input wire refresh_drain_i;
	input wire refresh_kind_i;
	input wire [BKW - 1:0] refresh_bank_i;
	output wire refresh_grant_o;
	input wire [15:0] t_rfc_i;
	input wire [7:0] t_rfc_pb_i;
	input wire zq_req_i;
	output wire zq_grant_o;
	input wire [15:0] t_zqcs_i;
	input wire maint_req_i;
	output wire maint_grant_o;
	input wire [4:0] maint_op_i;
	input wire [BKW - 1:0] maint_bank_i;
	input wire [ROW_WIDTH - 1:0] maint_row_i;
	input wire [COL_WIDTH - 1:0] maint_col_i;
	input wire [MAINT_EXTRA_WIDTH - 1:0] maint_extra_i;
	input wire maint_busy_i;
	input wire [(NUM_RANKS * NUM_BANKS) - 1:0] bank_act_ready_i;
	input wire [(NUM_RANKS * NUM_BANKS) - 1:0] bank_rdwr_ready_i;
	input wire [(NUM_RANKS * NUM_BANKS) - 1:0] bank_pre_ready_i;
	input wire [(NUM_RANKS * NUM_BANKS) - 1:0] bank_act_ready_la_i;
	input wire [(NUM_RANKS * NUM_BANKS) - 1:0] bank_rdwr_ready_la_i;
	input wire [(NUM_RANKS * NUM_BANKS) - 1:0] bank_pre_ready_la_i;
	input wire [(NUM_RANKS * NUM_BANKS) - 1:0] bank_row_active_i;
	input wire [((NUM_RANKS * NUM_BANKS) * ROW_WIDTH) - 1:0] bank_open_row_i;
	input wire [NUM_RANKS - 1:0] tfaw_ok_i;
	input wire [NUM_RANKS - 1:0] trrd_ok_i;
	input wire twtr_ok_i;
	input wire trtw_ok_i;
	input wire tccd_ok_i;
	input wire tccd_l_ok_i;
	input wire trrd_l_ok_i;
	output wire [BGW_EFF - 1:0] pick_group_o;
	input wire [7:0] t_ccd_i;
	input wire [NUM_ENTRIES - 1:0] wr_sch_valid_i;
	input wire [(NUM_ENTRIES * BKW) - 1:0] wr_sch_bank_i;
	input wire [(NUM_ENTRIES * ROW_WIDTH) - 1:0] wr_sch_row_i;
	input wire [(NUM_ENTRIES * COL_WIDTH) - 1:0] wr_sch_col_i;
	input wire [(NUM_ENTRIES * NUM_ENTRIES) - 1:0] wr_sch_older_i;
	input wire [NUM_ENTRIES - 1:0] wr_sch_pend_i;
	input wire [NUM_BANKS - 1:0] drain_close_ok_i;
	input wire wr_commit_ready_i;
	output wire wr_commit_valid_o;
	output wire [PTRW - 1:0] wr_commit_slot_o;
	input wire [NUM_ENTRIES - 1:0] rd_sch_valid_i;
	input wire [(NUM_ENTRIES * BKW) - 1:0] rd_sch_bank_i;
	input wire [(NUM_ENTRIES * ROW_WIDTH) - 1:0] rd_sch_row_i;
	input wire [(NUM_ENTRIES * COL_WIDTH) - 1:0] rd_sch_col_i;
	input wire [(NUM_ENTRIES * NUM_ENTRIES) - 1:0] rd_sch_older_i;
	input wire [NUM_ENTRIES - 1:0] rd_sch_pend_i;
	input wire [NUM_ENTRIES - 1:0] rd_sch_hit_i;
	input wire [NUM_ENTRIES - 1:0] wr_sch_hit_i;
	input wire rd_issue_ready_i;
	output wire rd_issue_valid_o;
	output wire [PTRW - 1:0] rd_issue_slot_o;
	output wire evt_act_o;
	output wire evt_rd_o;
	output wire evt_wr_o;
	output wire evt_pre_o;
	output wire evt_ap_o;
	output wire [RKW - 1:0] evt_rank_o;
	output wire [BKW - 1:0] evt_bank_o;
	output wire [ROW_WIDTH - 1:0] evt_row_o;
	output wire cmd_valid_o;
	output wire cmd_timeout_pre_o;
	input wire cmd_ready_i;
	output wire [4:0] cmd_op_o;
	output wire [RKW - 1:0] cmd_rank_o;
	output wire [BKW - 1:0] cmd_bank_o;
	output wire [ROW_WIDTH - 1:0] cmd_row_o;
	output wire [COL_WIDTH - 1:0] cmd_col_o;
	output wire cmd_ap_o;
	output wire [MAINT_EXTRA_WIDTH - 1:0] cmd_extra_o;
	output wire row2_act_o;
	output wire row2_pre_o;
	output wire [BKW - 1:0] row2_bank_o;
	output wire [ROW_WIDTH - 1:0] row2_row_o;
	output reg [31:0] stall_bp_o;
	output reg [31:0] stall_refresh_o;
	output reg [31:0] stall_turnaround_o;
	output reg [31:0] stall_tccd_o;
	output reg [31:0] stall_actlimit_o;
	output reg [31:0] stall_banktimer_o;
	output reg [31:0] stall_noreq_o;
	output reg [31:0] stall_zq_o;
	wire [1:0] w_order_mode;
	wire [1:0] w_row_sel;
	wire [1:0] w_col_sel;
	wire [1:0] w_access_pref;
	wire [1:0] w_prio_sub;
	wire w_qos_en;
	assign w_order_mode = (RUNTIME_PICK_MODES ? sched_order_mode_i : 2'd0);
	assign w_row_sel = (RUNTIME_PICK_MODES ? sched_row_sel_i : 2'd0);
	assign w_col_sel = (RUNTIME_PICK_MODES ? sched_col_sel_i : 2'd0);
	assign w_access_pref = (RUNTIME_PICK_MODES ? sched_access_pref_i : 2'd0);
	assign w_prio_sub = (RUNTIME_PICK_MODES ? sched_prio_sub_i : 2'd0);
	assign w_qos_en = (RUNTIME_PICK_MODES ? sched_qos_en_i : 1'b0);
	localparam signed [31:0] RK0 = 0;
	wire w_ap;
	assign w_ap = page_policy_i == 2'h1;
	wire [NUM_BANKS - 1:0] w_ap_bank;
	assign w_ap_bank = (ap_mode_en_i ? ap_close_i : {NUM_BANKS {w_ap}});
	reg [NUM_BANKS - 1:0] r_guard0;
	reg [NUM_BANKS - 1:0] r_guard1;
	reg r_pick_valid;
	reg [4:0] r_op;
	reg [BKW - 1:0] r_bank;
	reg [ROW_WIDTH - 1:0] r_row;
	reg [COL_WIDTH - 1:0] r_col_out;
	reg r_ap_out;
	reg r_do_act;
	reg r_do_rd;
	reg r_do_wr;
	reg r_do_pre;
	reg r_grant;
	reg r_do_to_pre;
	reg r_zq_grant;
	reg r_maint_grant;
	reg r_wr_commit;
	reg r_rd_issue;
	reg [PTRW - 1:0] r_commit_slot;
	reg [PTRW - 1:0] r_issue_slot;
	reg [MAINT_EXTRA_WIDTH - 1:0] r_cmd_extra;
	wire w_dual;
	wire r2_valid;
	wire r2_pre;
	wire [BKW - 1:0] r2_bank;
	reg [ROW_WIDTH - 1:0] r2_row;
	wire w2_load;
	wire w2_pre;
	wire [BKW - 1:0] w2_bank;
	wire [ROW_WIDTH - 1:0] w2_row;
	wire w2_hold;
	wire w2_fire;
	wire [NUM_BANKS - 1:0] w2_act_out;
	wire [NUM_BANKS - 1:0] w2_pre_out;
	wire [NUM_BANKS - 1:0] w2_act_pick;
	wire [NUM_BANKS - 1:0] w2_pre_pick;
	assign w_dual = DUAL_ISSUE && dual_issue_en_i;
	reg rd_col_f;
	reg wr_col_f;
	reg rd_act_f;
	reg wr_act_f;
	reg rd_pre_f;
	reg wr_pre_f;
	reg [PTRW - 1:0] rd_col_s;
	reg [PTRW - 1:0] wr_col_s;
	reg [PTRW - 1:0] rd_act_s;
	reg [PTRW - 1:0] wr_act_s;
	reg [PTRW - 1:0] rd_pre_s;
	reg [PTRW - 1:0] wr_pre_s;
	reg rd_col_ap;
	reg wr_col_ap;
	reg [BKW - 1:0] rd_col_bank;
	reg [BKW - 1:0] wr_col_bank;
	reg [BKW - 1:0] rd_act_bank;
	reg [BKW - 1:0] wr_act_bank;
	reg [BKW - 1:0] rd_pre_bank;
	reg [BKW - 1:0] wr_pre_bank;
	reg [COL_WIDTH - 1:0] rd_col_col;
	reg [COL_WIDTH - 1:0] wr_col_col;
	reg [ROW_WIDTH - 1:0] rd_act_row;
	reg [ROW_WIDTH - 1:0] wr_act_row;
	reg [ROW_WIDTH - 1:0] rd_col_row;
	reg [ROW_WIDTH - 1:0] wr_col_row;
	reg w_sel_rd_col_f;
	reg w_sel_wr_col_f;
	reg w_sel_rd_act_f;
	reg w_sel_wr_act_f;
	reg w_sel_rd_pre_f;
	reg w_sel_wr_pre_f;
	reg [PTRW - 1:0] w_sel_rd_col_s;
	reg [PTRW - 1:0] w_sel_wr_col_s;
	reg [PTRW - 1:0] w_sel_rd_act_s;
	reg [PTRW - 1:0] w_sel_wr_act_s;
	reg [PTRW - 1:0] w_sel_rd_pre_s;
	reg [PTRW - 1:0] w_sel_wr_pre_s;
	wire w_out_ready;
	wire w_fire_out;
	reg [15:0] r_zqcs_cnt;
	wire w_zq_busy;
	assign w_zq_busy = r_zqcs_cnt != 16'd0;
	wire [BGW_EFF - 1:0] w_pick_group;
	reg [BGW_EFF - 1:0] r_last_col_bg;
	reg [BGW_EFF - 1:0] r_last_act_bg;
	wire w_tccd_ls_ok;
	wire w_trrd_ls_ok;
	wire w_col_row_ok;
	assign w_col_row_ok = bank_row_active_i[(RK0 * NUM_BANKS) + r_bank] && (bank_open_row_i[((RK0 * NUM_BANKS) + r_bank) * ROW_WIDTH+:ROW_WIDTH] == r_row);
	reg [15:0] r_rfc_cnt;
	wire w_rfc_busy;
	assign w_rfc_busy = r_rfc_cnt != 16'd0;
	reg r_rfc_gt1;
	reg r_rfc_gt2;
	reg r_rfc_gt3;
	wire w_rfc_cls_blk;
	wire w_rfc_1b_blk;
	wire w_rfc_pick_blk;
	assign w_rfc_cls_blk = (REF_EARLY ? r_rfc_gt3 : w_rfc_busy);
	assign w_rfc_1b_blk = (REF_EARLY ? r_rfc_gt2 : w_rfc_busy);
	assign w_rfc_pick_blk = (REF_EARLY ? r_rfc_gt1 : w_rfc_busy);
	reg w_out_safe;
	wire w_out_reject;
	wire w_out_hold;
	always @(*) begin
		if (_sv2v_0)
			;
		w_out_safe = 1'b1;
		if (r_do_act)
			w_out_safe = (((((!maint_busy_i && bank_act_ready_i[(RK0 * NUM_BANKS) + r_bank]) && tfaw_ok_i[RK0]) && trrd_ok_i[RK0]) && w_trrd_ls_ok) && !w_zq_busy) && !(REF_EARLY && w_rfc_busy);
		else if (r_do_rd || r_do_wr)
			w_out_safe = (((!maint_busy_i && bank_rdwr_ready_i[(RK0 * NUM_BANKS) + r_bank]) && w_col_row_ok) && w_tccd_ls_ok) && !w_zq_busy;
		else if (r_do_pre)
			w_out_safe = (!maint_busy_i && bank_pre_ready_i[(RK0 * NUM_BANKS) + r_bank]) && !w_zq_busy;
	end
	reg [NUM_BANKS - 1:0] r_ap_closing;
	wire [NUM_BANKS - 1:0] w_ap_fire_bank;
	reg w_ap_sibling;
	wire w_ap_fire;
	function automatic signed [NUM_BANKS - 1:0] sv2v_cast_A03D0_signed;
		input reg signed [NUM_BANKS - 1:0] inp;
		sv2v_cast_A03D0_signed = inp;
	endfunction
	assign w_ap_fire_bank = ((w_fire_out && (r_do_rd || r_do_wr)) && w_ap_fire ? sv2v_cast_A03D0_signed(1) << r_bank : {NUM_BANKS {1'sb0}});
	wire w_act_hold;
	wire w_col_hold;
	wire w_pre_hold;
	assign w_pre_hold = (((PRE_EARLY && r_do_pre) && bank_row_active_i[(RK0 * NUM_BANKS) + r_bank]) && !bank_pre_ready_i[(RK0 * NUM_BANKS) + r_bank]) && bank_pre_ready_la_i[(RK0 * NUM_BANKS) + r_bank];
	assign w_act_hold = r_do_act && ((((bank_act_ready_i[(RK0 * NUM_BANKS) + r_bank] && !(tfaw_ok_i[RK0] && trrd_ok_i[RK0])) || (!bank_row_active_i[(RK0 * NUM_BANKS) + r_bank] && !bank_act_ready_i[(RK0 * NUM_BANKS) + r_bank])) || ((CLOSE_ON_DRAIN && r_ap_closing[r_bank]) && !bank_act_ready_i[(RK0 * NUM_BANKS) + r_bank])) || (REF_EARLY && w_rfc_busy));
	assign w_col_hold = (((r_do_rd || r_do_wr) && w_col_row_ok) && !bank_rdwr_ready_i[(RK0 * NUM_BANKS) + r_bank]) && bank_rdwr_ready_la_i[(RK0 * NUM_BANKS) + r_bank];
	assign w_out_hold = ((r_pick_valid && !maint_busy_i) && !w_zq_busy) && ((w_act_hold || w_col_hold) || w_pre_hold);
	assign w_out_reject = (r_pick_valid && !w_out_safe) && !w_out_hold;
	assign w_out_ready = (!r_pick_valid || (cmd_ready_i && !w_out_hold)) || w_out_reject;
	assign w_fire_out = (r_pick_valid && cmd_ready_i) && w_out_safe;
	wire w_prepick_col;
	wire w_prepick_preact;
	assign w_prepick_col = rd_col_f || wr_col_f;
	assign w_prepick_preact = ((rd_act_f || wr_act_f) || rd_pre_f) || wr_pre_f;
	wire w_inflight_col;
	wire w_inflight_preact;
	assign w_inflight_col = r_pick_valid && (r_do_rd || r_do_wr);
	assign w_inflight_preact = (r_pick_valid && (r_do_act || r_do_pre)) || r2_valid;
	reg [NUM_BANKS - 1:0] w_if_preact_pre;
	reg [NUM_BANKS - 1:0] w_if_preact_out;
	reg [NUM_BANKS - 1:0] w_if_col_pre;
	reg [NUM_BANKS - 1:0] w_if_col_out;
	reg [NUM_BANKS - 1:0] w_if_act_pre;
	always @(*) begin
		if (_sv2v_0)
			;
		w_if_act_pre = 1'sb0;
		if (rd_act_f)
			w_if_act_pre = w_if_act_pre | (sv2v_cast_A03D0_signed(1) << rd_act_bank);
		if (wr_act_f)
			w_if_act_pre = w_if_act_pre | (sv2v_cast_A03D0_signed(1) << wr_act_bank);
		w_if_preact_pre = 1'sb0;
		if (rd_act_f)
			w_if_preact_pre = w_if_preact_pre | (sv2v_cast_A03D0_signed(1) << rd_act_bank);
		if (wr_act_f)
			w_if_preact_pre = w_if_preact_pre | (sv2v_cast_A03D0_signed(1) << wr_act_bank);
		if (rd_pre_f)
			w_if_preact_pre = w_if_preact_pre | (sv2v_cast_A03D0_signed(1) << rd_pre_bank);
		if (wr_pre_f)
			w_if_preact_pre = w_if_preact_pre | (sv2v_cast_A03D0_signed(1) << wr_pre_bank);
		w_if_preact_out = (r_pick_valid && (r_do_act || r_do_pre) ? sv2v_cast_A03D0_signed(1) << r_bank : {NUM_BANKS {1'sb0}});
		if (r2_valid)
			w_if_preact_out = w_if_preact_out | (sv2v_cast_A03D0_signed(1) << r2_bank);
		w_if_col_pre = 1'sb0;
		if (rd_col_f)
			w_if_col_pre = w_if_col_pre | (sv2v_cast_A03D0_signed(1) << rd_col_bank);
		if (wr_col_f)
			w_if_col_pre = w_if_col_pre | (sv2v_cast_A03D0_signed(1) << wr_col_bank);
		w_if_col_out = (w_inflight_col ? sv2v_cast_A03D0_signed(1) << r_bank : {NUM_BANKS {1'sb0}});
	end
	wire [NUM_BANKS - 1:0] w_prepick_guard;
	assign w_prepick_guard = w_if_preact_pre;
	reg [NUM_BANKS - 1:0] r_actsh_vld;
	reg [NUM_BANKS - 1:0] r_pre_closing;
	reg [NUM_BANKS - 1:0] r_actg0;
	reg [NUM_BANKS - 1:0] r_actg1;
	reg [ROW_WIDTH - 1:0] r_actsh_row [0:NUM_BANKS - 1];
	wire [NUM_BANKS - 1:0] w_act_out;
	wire [NUM_BANKS - 1:0] w_pre_out;
	wire [NUM_BANKS - 1:0] w_act_pick;
	wire [NUM_BANKS - 1:0] w_pre_pick;
	wire [NUM_BANKS - 1:0] w_act_guard;
	wire [ROW_WIDTH - 1:0] w_pick_row;
	assign w_act_out = (r_pick_valid && r_do_act ? sv2v_cast_A03D0_signed(1) << r_bank : {NUM_BANKS {1'sb0}});
	assign w_pre_out = (r_pick_valid && r_do_pre ? sv2v_cast_A03D0_signed(1) << r_bank : {NUM_BANKS {1'sb0}});
	assign w2_act_out = (r2_valid && !r2_pre ? sv2v_cast_A03D0_signed(1) << r2_bank : {NUM_BANKS {1'sb0}});
	assign w2_pre_out = (r2_valid && r2_pre ? sv2v_cast_A03D0_signed(1) << r2_bank : {NUM_BANKS {1'sb0}});
	assign w_act_guard = (((((w_if_act_pre | w_act_out) | w_act_pick) | r_actg0) | r_actg1) | w2_act_out) | w2_act_pick;
	wire [NUM_BANKS - 1:0] w_act_guard_nf;
	assign w_act_guard_nf = (((w_if_act_pre | w_act_out) | w_act_pick) | w2_act_out) | w2_act_pick;
	wire [NUM_BANKS - 1:0] w_col_inflight_guard;
	assign w_col_inflight_guard = w_if_col_pre;
	reg [NUM_ENTRIES - 1:0] w_rd_col_inflight_ent;
	reg [NUM_ENTRIES - 1:0] w_wr_col_inflight_ent;
	always @(*) begin
		if (_sv2v_0)
			;
		w_rd_col_inflight_ent = 1'sb0;
		w_wr_col_inflight_ent = 1'sb0;
		if (rd_col_f)
			w_rd_col_inflight_ent[rd_col_s] = 1'b1;
		if (wr_col_f)
			w_wr_col_inflight_ent[wr_col_s] = 1'b1;
		if (r_pick_valid && r_do_rd)
			w_rd_col_inflight_ent[r_issue_slot] = 1'b1;
		if (r_pick_valid && r_do_wr)
			w_wr_col_inflight_ent[r_commit_slot] = 1'b1;
	end
	wire w_act_classify_gate;
	assign w_act_classify_gate = (w_access_pref == 2'd2 ? tfaw_ok_i[RK0] && trrd_ok_i[RK0] : 1'b1);
	wire [NUM_BANKS - 1:0] w_col_inflight_bank;
	assign w_col_inflight_bank = w_col_inflight_guard | (w_inflight_col ? sv2v_cast_A03D0_signed(1) << r_bank : {NUM_BANKS {1'sb0}});
	reg [7:0] r_tccd_fwd;
	reg [7:0] r_tccd_ld;
	reg r_tccd_gt1;
	reg r_tccd_gt2;
	reg r_pp_adv;
	wire w_col_in_prepick;
	wire w_col_sel_last;
	wire w_tccd_fwd_ok;
	wire w_tccd_1b_block;
	always @(posedge aclk or negedge aresetn)
		if (!aresetn) begin
			r_pp_adv <= 1'b0;
			r_tccd_gt1 <= 1'b0;
			r_tccd_gt2 <= 1'b0;
			r_tccd_ld <= 1'sb0;
		end
		else begin
			r_pp_adv <= w_out_ready;
			r_tccd_gt1 <= t_ccd_i > 8'd1;
			r_tccd_gt2 <= t_ccd_i > 8'd2;
			r_tccd_ld <= (t_ccd_i > 8'd2 ? t_ccd_i - 8'd2 : 8'd0);
		end
	assign w_col_in_prepick = rd_col_f || wr_col_f;
	assign w_col_sel_last = r_pp_adv && w_col_in_prepick;
	assign w_tccd_1b_block = w_col_in_prepick && r_tccd_gt1;
	assign w_tccd_fwd_ok = (r_tccd_fwd <= 8'd1) && !(w_col_sel_last && r_tccd_gt2);
	always @(posedge aclk or negedge aresetn)
		if (!aresetn)
			r_tccd_fwd <= 1'sb0;
		else if (w_col_sel_last)
			r_tccd_fwd <= r_tccd_ld;
		else if (r_tccd_fwd != 8'd0)
			r_tccd_fwd <= r_tccd_fwd - 8'd1;
	wire [NUM_BANKS - 1:0] w_guarded;
	assign w_guarded = ((((r_guard0 | r_guard1) | w_prepick_guard) | w_col_inflight_guard) | w_if_preact_out) | w_if_col_out;
	wire [NUM_BANKS - 1:0] w_guarded_to;
	assign w_guarded_to = ((((r_guard0 | r_guard1) | w_if_preact_pre) | w_if_col_pre) | w_if_preact_out) | w_if_col_out;
	wire [NUM_BANKS - 1:0] w_guarded_drain;
	assign w_guarded_drain = ((((r_guard0 | r_guard1) | w_if_act_pre) | w_if_col_pre) | w_if_preact_out) | w_if_col_out;
	wire [NUM_BANKS - 1:0] w_preact_bank_guard;
	assign w_preact_bank_guard = w_prepick_guard | w_if_preact_out;
	reg r_wrfire0;
	reg r_wrfire1;
	reg r_rdfire0;
	reg r_rdfire1;
	wire w_rd_turn_block;
	wire w_wr_turn_block;
	assign w_rd_turn_block = r_wrfire0 || r_wrfire1;
	assign w_wr_turn_block = r_rdfire0 || r_rdfire1;
	reg [NUM_BANKS - 1:0] r_apguard0;
	reg [NUM_BANKS - 1:0] r_apguard1;
	wire [NUM_BANKS - 1:0] w_ap_col_guard;
	assign w_ap_col_guard = r_apguard0 | r_apguard1;
	reg [NUM_BANKS - 1:0] r_preguard0;
	reg [NUM_BANKS - 1:0] r_preguard1;
	reg [NUM_BANKS - 1:0] r_preguard2;
	wire [NUM_BANKS - 1:0] w_pre_col_guard;
	assign w_pre_col_guard = (r_preguard0 | r_preguard1) | r_preguard2;
	wire [NUM_BANKS - 1:0] w_guarded_drain_rf;
	assign w_guarded_drain_rf = ((((((r_actg0 | r_actg1) | w_pre_col_guard) | r_pre_closing) | r_ap_closing) | w_ap_col_guard) | w_if_act_pre) | w_if_preact_out;
	wire w_ref_inflight;
	assign w_ref_inflight = r_pick_valid && r_grant;
	reg [(NUM_RANKS * NUM_BANKS) - 1:0] r_bank_act_ready;
	reg [(NUM_RANKS * NUM_BANKS) - 1:0] r_bank_rdwr_ready;
	reg [(NUM_RANKS * NUM_BANKS) - 1:0] r_bank_pre_ready;
	reg [(NUM_RANKS * NUM_BANKS) - 1:0] r_bank_row_active;
	reg [((NUM_RANKS * NUM_BANKS) * ROW_WIDTH) - 1:0] r_bank_open_row;
	always @(posedge aclk or negedge aresetn)
		if (!aresetn) begin
			r_bank_act_ready <= 1'sb0;
			r_bank_rdwr_ready <= 1'sb0;
			r_bank_pre_ready <= 1'sb0;
			r_bank_row_active <= 1'sb0;
			r_bank_open_row <= 1'sb0;
		end
		else begin
			r_bank_act_ready <= bank_act_ready_la_i;
			r_bank_rdwr_ready <= bank_rdwr_ready_la_i;
			r_bank_pre_ready <= bank_pre_ready_la_i;
			r_bank_row_active <= bank_row_active_i;
			r_bank_open_row <= bank_open_row_i;
		end
	function automatic [BKW - 1:0] f_bank;
		input reg [(NUM_ENTRIES * BKW) - 1:0] v;
		input reg [PTRW - 1:0] e;
		f_bank = v[e * BKW+:BKW];
	endfunction
	function automatic [ROW_WIDTH - 1:0] f_row;
		input reg [(NUM_ENTRIES * ROW_WIDTH) - 1:0] v;
		input reg [PTRW - 1:0] e;
		f_row = v[e * ROW_WIDTH+:ROW_WIDTH];
	endfunction
	function automatic [COL_WIDTH - 1:0] f_col;
		input reg [(NUM_ENTRIES * COL_WIDTH) - 1:0] v;
		input reg [PTRW - 1:0] e;
		f_col = v[e * COL_WIDTH+:COL_WIDTH];
	endfunction
	function automatic [BKW - 1:0] f_bank_oh;
		input reg [(NUM_ENTRIES * BKW) - 1:0] v;
		input reg [NUM_ENTRIES - 1:0] oh;
		reg [BKW - 1:0] r;
		begin
			r = 1'sb0;
			begin : sv2v_autoblock_1
				reg signed [31:0] i;
				for (i = 0; i < NUM_ENTRIES; i = i + 1)
					r = r | (v[i * BKW+:BKW] & {BKW {oh[i]}});
			end
			f_bank_oh = r;
		end
	endfunction
	function automatic [ROW_WIDTH - 1:0] f_row_oh;
		input reg [(NUM_ENTRIES * ROW_WIDTH) - 1:0] v;
		input reg [NUM_ENTRIES - 1:0] oh;
		reg [ROW_WIDTH - 1:0] r;
		begin
			r = 1'sb0;
			begin : sv2v_autoblock_2
				reg signed [31:0] i;
				for (i = 0; i < NUM_ENTRIES; i = i + 1)
					r = r | (v[i * ROW_WIDTH+:ROW_WIDTH] & {ROW_WIDTH {oh[i]}});
			end
			f_row_oh = r;
		end
	endfunction
	function automatic [COL_WIDTH - 1:0] f_col_oh;
		input reg [(NUM_ENTRIES * COL_WIDTH) - 1:0] v;
		input reg [NUM_ENTRIES - 1:0] oh;
		reg [COL_WIDTH - 1:0] r;
		begin
			r = 1'sb0;
			begin : sv2v_autoblock_3
				reg signed [31:0] i;
				for (i = 0; i < NUM_ENTRIES; i = i + 1)
					r = r | (v[i * COL_WIDTH+:COL_WIDTH] & {COL_WIDTH {oh[i]}});
			end
			f_col_oh = r;
		end
	endfunction
	function automatic signed [NUM_ENTRIES - 1:0] sv2v_cast_B21B5_signed;
		input reg signed [NUM_ENTRIES - 1:0] inp;
		sv2v_cast_B21B5_signed = inp;
	endfunction
	function automatic [NUM_ENTRIES - 1:0] f_lowbit;
		input reg [NUM_ENTRIES - 1:0] x;
		f_lowbit = x & (~x + sv2v_cast_B21B5_signed(1));
	endfunction
	function automatic signed [PTRW - 1:0] sv2v_cast_E6D00_signed;
		input reg signed [PTRW - 1:0] inp;
		sv2v_cast_E6D00_signed = inp;
	endfunction
	function automatic [PTRW - 1:0] f_enc;
		input reg [NUM_ENTRIES - 1:0] oh;
		reg [PTRW - 1:0] r;
		begin
			r = 1'sb0;
			begin : sv2v_autoblock_4
				reg signed [31:0] i;
				for (i = 0; i < NUM_ENTRIES; i = i + 1)
					if (oh[i])
						r = r | sv2v_cast_E6D00_signed(i);
			end
			f_enc = r;
		end
	endfunction
	reg w_ap_conflict;
	function automatic signed [31:0] sv2v_cast_32_signed;
		input reg signed [31:0] inp;
		sv2v_cast_32_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		w_ap_sibling = 1'b0;
		w_ap_conflict = 1'b0;
		if (r_pick_valid && (r_do_rd || r_do_wr)) begin : sv2v_autoblock_5
			reg signed [31:0] j;
			for (j = 0; j < NUM_ENTRIES; j = j + 1)
				begin
					if (((rd_sch_valid_i[j] || rd_sch_pend_i[j]) && !(r_do_rd && (j == sv2v_cast_32_signed(r_issue_slot)))) && (f_bank(rd_sch_bank_i, sv2v_cast_E6D00_signed(j)) == r_bank)) begin
						if (f_row(rd_sch_row_i, sv2v_cast_E6D00_signed(j)) == r_row)
							w_ap_sibling = 1'b1;
						else
							w_ap_conflict = 1'b1;
					end
					if (((wr_sch_valid_i[j] || wr_sch_pend_i[j]) && !(r_do_wr && (j == sv2v_cast_32_signed(r_commit_slot)))) && (f_bank(wr_sch_bank_i, sv2v_cast_E6D00_signed(j)) == r_bank)) begin
						if (f_row(wr_sch_row_i, sv2v_cast_E6D00_signed(j)) == r_row)
							w_ap_sibling = 1'b1;
						else
							w_ap_conflict = 1'b1;
					end
				end
		end
	end
	wire w_ap_last;
	assign w_ap_last = ((CLOSE_ON_DRAIN && drain_close_ok_i[r_bank]) || (AP_ON_CONFLICT && w_ap_conflict)) || ((AP_DRAIN_OPEN && !ap_mode_en_i) && (page_policy_i == 2'h0));
	assign w_ap_fire = ((r_pick_valid && (r_do_rd || r_do_wr)) && (r_ap_out || w_ap_last)) && !w_ap_sibling;
	localparam signed [31:0] POOL = 2 * NUM_ENTRIES;
	localparam signed [31:0] PTXW = PTRW + 1;
	wire [POOL - 1:0] pool_valid;
	wire [(POOL * BKW) - 1:0] pool_bank;
	wire [(POOL * ROW_WIDTH) - 1:0] pool_row;
	wire [(POOL * COL_WIDTH) - 1:0] pool_col;
	assign pool_valid = {wr_sch_valid_i, rd_sch_valid_i};
	wire [POOL - 1:0] pool_live;
	assign pool_live = {wr_sch_valid_i | wr_sch_pend_i, rd_sch_valid_i | rd_sch_pend_i};
	assign pool_bank = {wr_sch_bank_i, rd_sch_bank_i};
	assign pool_row = {wr_sch_row_i, rd_sch_row_i};
	assign pool_col = {wr_sch_col_i, rd_sch_col_i};
	wire [POOL - 1:0] pool_hit;
	assign pool_hit = {wr_sch_hit_i, rd_sch_hit_i};
	function automatic [BKW - 1:0] f_pool_bank;
		input reg [PTXW - 1:0] e;
		f_pool_bank = pool_bank[e * BKW+:BKW];
	endfunction
	function automatic [ROW_WIDTH - 1:0] f_pool_row;
		input reg [PTXW - 1:0] e;
		f_pool_row = pool_row[e * ROW_WIDTH+:ROW_WIDTH];
	endfunction
	function automatic [COL_WIDTH - 1:0] f_pool_col;
		input reg [PTXW - 1:0] e;
		f_pool_col = pool_col[e * COL_WIDTH+:COL_WIDTH];
	endfunction
	reg [POOL - 1:0] pool_col_m;
	reg [POOL - 1:0] pool_act_m;
	reg [POOL - 1:0] pool_pre_m;
	wire [NUM_ENTRIES - 1:0] rd_col_m;
	wire [NUM_ENTRIES - 1:0] rd_act_m;
	wire [NUM_ENTRIES - 1:0] rd_pre_m;
	wire [NUM_ENTRIES - 1:0] wr_col_m;
	wire [NUM_ENTRIES - 1:0] wr_act_m;
	wire [NUM_ENTRIES - 1:0] wr_pre_m;
	assign rd_col_m = pool_col_m[NUM_ENTRIES - 1:0];
	assign rd_act_m = pool_act_m[NUM_ENTRIES - 1:0];
	assign rd_pre_m = pool_pre_m[NUM_ENTRIES - 1:0];
	assign wr_col_m = pool_col_m[POOL - 1:NUM_ENTRIES];
	assign wr_act_m = pool_act_m[POOL - 1:NUM_ENTRIES];
	assign wr_pre_m = pool_pre_m[POOL - 1:NUM_ENTRIES];
	reg [NUM_BANKS - 1:0] w_ref_col_block;
	wire w_col_pend;
	reg [NUM_BANKS - 1:0] w_bk_hit_ok;
	reg [NUM_BANKS - 1:0] w_bk_col_com;
	reg [NUM_BANKS - 1:0] w_bk_col_hitx;
	reg [NUM_BANKS - 1:0] w_bk_act_ok;
	reg [NUM_BANKS - 1:0] w_bk_pre_ok;
	reg [NUM_BANKS - 1:0] w_bk_pre_early;
	reg [POOL - 1:0] w_pool_phit;
	function automatic signed [PTXW - 1:0] sv2v_cast_2D38A_signed;
		input reg signed [PTXW - 1:0] inp;
		sv2v_cast_2D38A_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_6
			reg signed [31:0] e;
			for (e = 0; e < POOL; e = e + 1)
				begin : sv2v_autoblock_7
					reg [BKW - 1:0] hbank;
					reg [ROW_WIDTH - 1:0] hrow;
					hbank = f_pool_bank(sv2v_cast_2D38A_signed(e));
					hrow = f_pool_row(sv2v_cast_2D38A_signed(e));
					w_pool_phit[e] = (ROW_HIT_HELD ? pool_hit[e] : r_bank_row_active[(RK0 * NUM_BANKS) + hbank] && (hrow == r_bank_open_row[((RK0 * NUM_BANKS) + hbank) * ROW_WIDTH+:ROW_WIDTH]));
				end
		end
	end
	reg r_dir_w;
	reg [NUM_BANKS - 1:0] w_bk_open_dmd;
	reg [NUM_BANKS - 1:0] w_bk_open_own;
	reg [NUM_BANKS - 1:0] w_bk_open_rd;
	reg [NUM_BANKS - 1:0] w_bk_open_wr;
	reg [NUM_BANKS - 1:0] w_bk_rd_dmd;
	reg [NUM_BANKS - 1:0] w_bk_wr_dmd;
	reg [NUM_BANKS - 1:0] r_bk_rd_dmd;
	reg [NUM_BANKS - 1:0] r_bk_wr_dmd;
	always @(*) begin
		if (_sv2v_0)
			;
		w_bk_open_rd = 1'sb0;
		w_bk_open_wr = 1'sb0;
		w_bk_rd_dmd = 1'sb0;
		w_bk_wr_dmd = 1'sb0;
		begin : sv2v_autoblock_8
			reg signed [31:0] e;
			for (e = 0; e < POOL; e = e + 1)
				begin : sv2v_autoblock_9
					reg mdir;
					reg [PTRW - 1:0] mslot;
					reg [BKW - 1:0] mbank;
					reg minfl;
					mdir = e >= NUM_ENTRIES;
					mslot = sv2v_cast_E6D00_signed((mdir ? e - NUM_ENTRIES : e));
					mbank = f_pool_bank(sv2v_cast_2D38A_signed(e));
					minfl = (mdir ? w_wr_col_inflight_ent[mslot] : w_rd_col_inflight_ent[mslot]);
					if ((pool_live[e] && w_pool_phit[e]) && !minfl) begin
						if (mdir)
							w_bk_open_wr[mbank] = 1'b1;
						else
							w_bk_open_rd[mbank] = 1'b1;
					end
					if (pool_live[e]) begin
						if (mdir)
							w_bk_wr_dmd[mbank] = 1'b1;
						else
							w_bk_rd_dmd[mbank] = 1'b1;
					end
				end
		end
		w_bk_open_own = (!RD_PRIO ? w_bk_open_rd | w_bk_open_wr : (r_dir_w ? w_bk_open_wr : w_bk_open_rd));
		w_bk_open_dmd = (!PRE_EARLY ? {NUM_BANKS {1'sb0}} : w_bk_open_own);
	end
	always @(posedge aclk or negedge aresetn)
		if (!aresetn) begin
			r_bk_rd_dmd <= 1'sb0;
			r_bk_wr_dmd <= 1'sb0;
		end
		else begin
			r_bk_rd_dmd <= (RD_PRIO ? w_bk_rd_dmd : {NUM_BANKS {1'sb0}});
			r_bk_wr_dmd <= (RD_PRIO ? w_bk_wr_dmd : {NUM_BANKS {1'sb0}});
		end
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_10
			reg signed [31:0] b;
			for (b = 0; b < NUM_BANKS; b = b + 1)
				begin : sv2v_autoblock_11
					reg bap_now;
					reg bclosing;
					bap_now = (((AP_NEXT_ROW_EARLY && CLOSE_ON_DRAIN) && w_ap_fire_bank[b]) && r_do_rd) && (!w_col_pend || (ANRE_LANE && w_dual));
					bclosing = ((((((CLOSE_ON_DRAIN && r_ap_closing[b]) || bap_now) || r_pre_closing[b]) || w_pre_out[b]) || w_pre_pick[b]) || w2_pre_out[b]) || w2_pre_pick[b];
					w_bk_hit_ok[b] = (((r_bank_rdwr_ready[(RK0 * NUM_BANKS) + b] && !r_ap_closing[b]) && !w_pre_col_guard[b]) && !w_preact_bank_guard[b]) && !w_ap_col_guard[b];
					w_bk_col_com[b] = !(w_ap_bank[b] && w_col_inflight_bank[b]) && !w_ref_col_block[b];
					w_bk_col_hitx[b] = AP_GUARD_SAME_ROW && !w_ref_col_block[b];
					w_bk_act_ok[b] = ((!r_bank_row_active[(RK0 * NUM_BANKS) + b] && r_bank_act_ready[(RK0 * NUM_BANKS) + b]) || bclosing) && !(ANRE_LANE && bap_now ? w_act_guard_nf[b] : w_act_guard[b]);
					w_bk_pre_ok[b] = ((r_bank_row_active[(RK0 * NUM_BANKS) + b] && !w_guarded[b]) && r_bank_pre_ready[(RK0 * NUM_BANKS) + b]) && !(PRE_HOLD_HIT && w_bk_open_own[b]);
					w_bk_pre_early[b] = ((((((((((((PRE_EARLY && r_bank_row_active[(RK0 * NUM_BANKS) + b]) && r_bank_pre_ready[(RK0 * NUM_BANKS) + b]) && !w_bk_open_dmd[b]) && !w_ap_bank[b]) && !r_ap_closing[b]) && !w_ap_col_guard[b]) && !w_act_guard[b]) && !w_if_preact_pre[b]) && !w_if_preact_out[b]) && !w_pre_pick[b]) && !w2_pre_pick[b]) && !r_pre_closing[b]) && !w_pre_col_guard[b];
				end
		end
	end
	always @(*) begin
		if (_sv2v_0)
			;
		pool_col_m = 1'sb0;
		pool_act_m = 1'sb0;
		pool_pre_m = 1'sb0;
		begin : sv2v_autoblock_12
			reg signed [31:0] e;
			for (e = 0; e < POOL; e = e + 1)
				begin : sv2v_autoblock_13
					reg pdir;
					reg signed [31:0] pslot;
					reg [BKW - 1:0] pbank;
					reg [ROW_WIDTH - 1:0] prow;
					reg phit;
					reg phit_spec;
					reg psame;
					pdir = e >= NUM_ENTRIES;
					pslot = (pdir ? e - NUM_ENTRIES : e);
					pbank = f_pool_bank(sv2v_cast_2D38A_signed(e));
					prow = f_pool_row(sv2v_cast_2D38A_signed(e));
					phit = w_pool_phit[e];
					phit_spec = ((((w_act_pick[pbank] && (w_pick_row == prow)) || (w_act_out[pbank] && (r_row == prow))) || (w2_act_pick[pbank] && (w2_row == prow))) || (w2_act_out[pbank] && (r2_row == prow))) || (r_actsh_vld[pbank] && (r_actsh_row[pbank] == prow));
					psame = (!((rd_col_f && (rd_col_bank == pbank)) && (rd_col_row != prow)) && !((wr_col_f && (wr_col_bank == pbank)) && (wr_col_row != prow))) && !((w_inflight_col && (r_bank == pbank)) && (r_row != prow));
					if (pool_valid[e]) begin
						pool_col_m[e] = ((((((((phit && w_bk_hit_ok[pbank]) || (phit_spec && (!w_ap_col_guard[pbank] || (AP_NEXT_ROW_EARLY && !phit)))) && w_tccd_fwd_ok) && (pdir ? trtw_ok_i : twtr_ok_i)) && (pdir ? wr_commit_ready_i : rd_issue_ready_i)) && (w_bk_col_com[pbank] || (psame && w_bk_col_hitx[pbank]))) && !(pdir ? w_wr_col_inflight_ent[pslot] : w_rd_col_inflight_ent[pslot])) && (pdir ? !w_wr_turn_block : !w_rd_turn_block)) && w_tccd_ls_ok;
						pool_act_m[e] = (w_bk_act_ok[pbank] && w_act_classify_gate) && !w_rfc_cls_blk;
						pool_pre_m[e] = (w_bk_pre_ok[pbank] || w_bk_pre_early[pbank]) && !phit;
					end
				end
		end
	end
	function automatic signed [BKW - 1:0] sv2v_cast_1D528_signed;
		input reg signed [BKW - 1:0] inp;
		sv2v_cast_1D528_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_14
			reg signed [31:0] b;
			for (b = 0; b < NUM_BANKS; b = b + 1)
				w_ref_col_block[b] = (refresh_req_i || refresh_drain_i) && (!refresh_kind_i || (sv2v_cast_1D528_signed(b) == refresh_bank_i));
		end
	end
	function automatic [NUM_ENTRIES - 1:0] oh_oldest;
		input reg [NUM_ENTRIES - 1:0] mask;
		input reg [(NUM_ENTRIES * NUM_ENTRIES) - 1:0] older;
		reg [NUM_ENTRIES - 1:0] is_old;
		begin
			begin : sv2v_autoblock_15
				reg signed [31:0] i;
				for (i = 0; i < NUM_ENTRIES; i = i + 1)
					begin : sv2v_autoblock_16
						reg [NUM_ENTRIES - 1:0] orow;
						reg ge_all;
						orow = older[i * NUM_ENTRIES+:NUM_ENTRIES];
						ge_all = 1'b1;
						begin : sv2v_autoblock_17
							reg signed [31:0] j;
							for (j = 0; j < NUM_ENTRIES; j = j + 1)
								if (((j != i) && mask[j]) && !orow[j])
									ge_all = 1'b0;
						end
						is_old[i] = mask[i] && ge_all;
					end
			end
			oh_oldest = f_lowbit(is_old);
		end
	endfunction
	localparam [1:0] ORDER_IN_ORDER = 2'd1;
	localparam [1:0] ORDER_AGE_THR = 2'd3;
	localparam [0:0] SUPPORT_GLOBAL_ORDER = 1'b0;
	reg [NUM_ENTRIES - 1:0] w_rd_head;
	reg [NUM_ENTRIES - 1:0] w_wr_head;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_18
			reg signed [31:0] i;
			for (i = 0; i < NUM_ENTRIES; i = i + 1)
				begin : sv2v_autoblock_19
					reg older_rd;
					reg older_wr;
					older_rd = 1'b0;
					older_wr = 1'b0;
					begin : sv2v_autoblock_20
						reg signed [31:0] j;
						for (j = 0; j < NUM_ENTRIES; j = j + 1)
							begin
								if (((j != i) && rd_sch_valid_i[j]) && rd_sch_older_i[(j * NUM_ENTRIES) + i])
									older_rd = 1'b1;
								if (((j != i) && wr_sch_valid_i[j]) && wr_sch_older_i[(j * NUM_ENTRIES) + i])
									older_wr = 1'b1;
							end
					end
					w_rd_head[i] = rd_sch_valid_i[i] && !older_rd;
					w_wr_head[i] = wr_sch_valid_i[i] && !older_wr;
				end
		end
	end
	wire w_rd_head_wins;
	assign w_rd_head_wins = !(|wr_sch_valid_i) || (|rd_sch_valid_i && (rd_sch_head_rel_i >= wr_sch_head_rel_i));
	wire w_boost_any;
	assign w_boost_any = |rd_sch_age_exceed_i || |wr_sch_age_exceed_i;
	reg [NUM_ENTRIES - 1:0] rd_col_me;
	reg [NUM_ENTRIES - 1:0] rd_act_me;
	reg [NUM_ENTRIES - 1:0] rd_pre_me;
	reg [NUM_ENTRIES - 1:0] wr_col_me;
	reg [NUM_ENTRIES - 1:0] wr_act_me;
	reg [NUM_ENTRIES - 1:0] wr_pre_me;
	always @(*) begin
		if (_sv2v_0)
			;
		rd_col_me = rd_col_m;
		rd_act_me = rd_act_m;
		rd_pre_me = rd_pre_m;
		wr_col_me = wr_col_m;
		wr_act_me = wr_act_m;
		wr_pre_me = wr_pre_m;
		if (w_order_mode == ORDER_IN_ORDER) begin
			rd_col_me = rd_col_me & w_rd_head;
			rd_act_me = rd_act_me & w_rd_head;
			rd_pre_me = rd_pre_me & w_rd_head;
			wr_col_me = wr_col_me & w_wr_head;
			wr_act_me = wr_act_me & w_wr_head;
			wr_pre_me = wr_pre_me & w_wr_head;
			if (SUPPORT_GLOBAL_ORDER) begin
				if (w_rd_head_wins) begin
					wr_col_me = 1'sb0;
					wr_act_me = 1'sb0;
					wr_pre_me = 1'sb0;
				end
				else begin
					rd_col_me = 1'sb0;
					rd_act_me = 1'sb0;
					rd_pre_me = 1'sb0;
				end
			end
		end
		else if ((w_order_mode == ORDER_AGE_THR) && w_boost_any) begin
			rd_col_me = rd_col_me & rd_sch_age_exceed_i;
			rd_act_me = rd_act_me & rd_sch_age_exceed_i;
			rd_pre_me = rd_pre_me & rd_sch_age_exceed_i;
			wr_col_me = wr_col_me & wr_sch_age_exceed_i;
			wr_act_me = wr_act_me & wr_sch_age_exceed_i;
			wr_pre_me = wr_pre_me & wr_sch_age_exceed_i;
		end
	end
	localparam signed [31:0] POPW = $clog2(NUM_ENTRIES + 1);
	reg [POPW - 1:0] rd_pop [0:NUM_ENTRIES - 1];
	reg [POPW - 1:0] wr_pop [0:NUM_ENTRIES - 1];
	reg [POPW - 1:0] rd_xpop [0:NUM_ENTRIES - 1];
	reg [POPW - 1:0] wr_xpop [0:NUM_ENTRIES - 1];
	function automatic signed [POPW - 1:0] sv2v_cast_15CC9_signed;
		input reg signed [POPW - 1:0] inp;
		sv2v_cast_15CC9_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_21
			reg signed [31:0] i;
			for (i = 0; i < NUM_ENTRIES; i = i + 1)
				begin
					rd_pop[i] = 1'sb0;
					wr_pop[i] = 1'sb0;
					rd_xpop[i] = 1'sb0;
					wr_xpop[i] = 1'sb0;
				end
		end
		begin : sv2v_autoblock_22
			reg signed [31:0] e;
			for (e = 0; e < POOL; e = e + 1)
				begin : sv2v_autoblock_23
					reg pdir;
					reg signed [31:0] pslot;
					reg [BKW - 1:0] ppbk;
					reg [ROW_WIDTH - 1:0] pprw;
					pdir = e >= NUM_ENTRIES;
					pslot = (pdir ? e - NUM_ENTRIES : e);
					ppbk = f_pool_bank(sv2v_cast_2D38A_signed(e));
					pprw = f_pool_row(sv2v_cast_2D38A_signed(e));
					begin : sv2v_autoblock_24
						reg signed [31:0] j;
						for (j = 0; j < POOL; j = j + 1)
							begin
								if (((pool_valid[j] && ((j >= NUM_ENTRIES) == pdir)) && (f_pool_bank(sv2v_cast_2D38A_signed(j)) == ppbk)) && (f_pool_row(sv2v_cast_2D38A_signed(j)) == pprw)) begin
									if (pdir)
										wr_pop[pslot] = wr_pop[pslot] + sv2v_cast_15CC9_signed(1);
									else
										rd_pop[pslot] = rd_pop[pslot] + sv2v_cast_15CC9_signed(1);
								end
								if (((pool_live[j] && ((j >= NUM_ENTRIES) != pdir)) && (f_pool_bank(sv2v_cast_2D38A_signed(j)) == ppbk)) && (f_pool_row(sv2v_cast_2D38A_signed(j)) == pprw)) begin
									if (pdir)
										wr_xpop[pslot] = wr_xpop[pslot] + sv2v_cast_15CC9_signed(1);
									else
										rd_xpop[pslot] = rd_xpop[pslot] + sv2v_cast_15CC9_signed(1);
								end
							end
					end
				end
		end
	end
	function automatic [NUM_ENTRIES - 1:0] oh_sel;
		input reg [1:0] sel;
		input reg [NUM_ENTRIES - 1:0] mask;
		input reg [(NUM_ENTRIES * NUM_ENTRIES) - 1:0] older;
		input reg [(NUM_ENTRIES * POPW) - 1:0] pops;
		reg [NUM_ENTRIES - 1:0] is_best;
		begin
			begin : sv2v_autoblock_25
				reg signed [31:0] i;
				for (i = 0; i < NUM_ENTRIES; i = i + 1)
					begin : sv2v_autoblock_26
						reg [NUM_ENTRIES - 1:0] orow;
						reg best;
						orow = older[i * NUM_ENTRIES+:NUM_ENTRIES];
						best = 1'b1;
						begin : sv2v_autoblock_27
							reg signed [31:0] j;
							for (j = 0; j < NUM_ENTRIES; j = j + 1)
								if ((j != i) && mask[j]) begin : sv2v_autoblock_28
									reg j_pop_wins;
									reg pop_tie;
									j_pop_wins = (sel == 2'd1 ? pops[((NUM_ENTRIES - 1) - j) * POPW+:POPW] > pops[((NUM_ENTRIES - 1) - i) * POPW+:POPW] : (sel == 2'd2 ? pops[((NUM_ENTRIES - 1) - j) * POPW+:POPW] < pops[((NUM_ENTRIES - 1) - i) * POPW+:POPW] : 1'b0));
									pop_tie = (sel == 2'd0) || (pops[((NUM_ENTRIES - 1) - j) * POPW+:POPW] == pops[((NUM_ENTRIES - 1) - i) * POPW+:POPW]);
									if (j_pop_wins || (pop_tie && !orow[j]))
										best = 1'b0;
								end
						end
						is_best[i] = mask[i] && best;
					end
			end
			oh_sel = f_lowbit(is_best);
		end
	endfunction
	localparam signed [31:0] QL = (NUM_ENTRIES > 1 ? $clog2(NUM_ENTRIES) : 1);
	function automatic [NUM_ENTRIES - 1:0] qos_top;
		input reg [NUM_ENTRIES - 1:0] mask;
		input reg [(NUM_ENTRIES * 4) - 1:0] qosv;
		reg [3:0] v [0:NUM_ENTRIES - 1];
		reg [NUM_ENTRIES - 1:0] out;
		begin
			begin : sv2v_autoblock_29
				reg signed [31:0] i;
				for (i = 0; i < NUM_ENTRIES; i = i + 1)
					v[i] = (mask[i] ? qosv[i * 4+:4] : 4'd0);
			end
			begin : sv2v_autoblock_30
				reg signed [31:0] l;
				for (l = 0; l < QL; l = l + 1)
					begin : sv2v_autoblock_31
						reg signed [31:0] i;
						for (i = 0; i < NUM_ENTRIES; i = i + (2 << l))
							if ((i + (1 << l)) < NUM_ENTRIES) begin
								if (v[i + (1 << l)] > v[i])
									v[i] = v[i + (1 << l)];
							end
					end
			end
			begin : sv2v_autoblock_32
				reg signed [31:0] i;
				for (i = 0; i < NUM_ENTRIES; i = i + 1)
					out[i] = mask[i] && (qosv[i * 4+:4] == v[0]);
			end
			qos_top = out;
		end
	endfunction
	reg [NUM_ENTRIES - 1:0] rd_col_q;
	reg [NUM_ENTRIES - 1:0] rd_act_q;
	reg [NUM_ENTRIES - 1:0] rd_pre_q;
	reg [NUM_ENTRIES - 1:0] wr_col_q;
	reg [NUM_ENTRIES - 1:0] wr_act_q;
	reg [NUM_ENTRIES - 1:0] wr_pre_q;
	always @(*) begin
		if (_sv2v_0)
			;
		rd_col_q = (w_qos_en ? qos_top(rd_col_me, rd_sch_qos_i) : rd_col_me);
		rd_act_q = (w_qos_en ? qos_top(rd_act_me, rd_sch_qos_i) : rd_act_me);
		rd_pre_q = (w_qos_en ? qos_top(rd_pre_me, rd_sch_qos_i) : rd_pre_me);
		wr_col_q = (w_qos_en ? qos_top(wr_col_me, wr_sch_qos_i) : wr_col_me);
		wr_act_q = (w_qos_en ? qos_top(wr_act_me, wr_sch_qos_i) : wr_act_me);
		wr_pre_q = (w_qos_en ? qos_top(wr_pre_me, wr_sch_qos_i) : wr_pre_me);
	end
	reg [NUM_ENTRIES - 1:0] r_rd_col_q;
	reg [NUM_ENTRIES - 1:0] r_rd_act_q;
	reg [NUM_ENTRIES - 1:0] r_rd_pre_q;
	reg [NUM_ENTRIES - 1:0] r_wr_col_q;
	reg [NUM_ENTRIES - 1:0] r_wr_act_q;
	reg [NUM_ENTRIES - 1:0] r_wr_pre_q;
	reg [(NUM_ENTRIES * NUM_ENTRIES) - 1:0] r_rd_older;
	reg [(NUM_ENTRIES * NUM_ENTRIES) - 1:0] r_wr_older;
	reg [(NUM_ENTRIES * POPW) - 1:0] r_rd_pop;
	reg [(NUM_ENTRIES * POPW) - 1:0] r_wr_pop;
	reg [POPW - 1:0] r_rd_xpop [0:NUM_ENTRIES - 1];
	reg [POPW - 1:0] r_wr_xpop [0:NUM_ENTRIES - 1];
	reg [1:0] r_col_sel;
	reg [1:0] r_row_sel;
	reg [NUM_BANKS - 1:0] r_ap_snap;
	always @(posedge aclk or negedge aresetn)
		if (!aresetn) begin
			r_rd_col_q <= 1'sb0;
			r_rd_act_q <= 1'sb0;
			r_rd_pre_q <= 1'sb0;
			r_wr_col_q <= 1'sb0;
			r_wr_act_q <= 1'sb0;
			r_wr_pre_q <= 1'sb0;
			r_rd_older <= 1'sb0;
			r_wr_older <= 1'sb0;
			r_col_sel <= 1'sb0;
			r_row_sel <= 1'sb0;
			r_ap_snap <= 1'sb0;
			begin : sv2v_autoblock_33
				reg signed [31:0] i;
				for (i = 0; i < NUM_ENTRIES; i = i + 1)
					begin
						r_rd_pop[((NUM_ENTRIES - 1) - i) * POPW+:POPW] <= 1'sb0;
						r_wr_pop[((NUM_ENTRIES - 1) - i) * POPW+:POPW] <= 1'sb0;
					end
			end
		end
		else if (w_out_ready) begin
			r_rd_col_q <= rd_col_q;
			r_rd_act_q <= rd_act_q;
			r_rd_pre_q <= rd_pre_q;
			r_wr_col_q <= wr_col_q;
			r_wr_act_q <= wr_act_q;
			r_wr_pre_q <= wr_pre_q;
			r_rd_older <= rd_sch_older_i;
			r_wr_older <= wr_sch_older_i;
			r_col_sel <= w_col_sel;
			r_row_sel <= w_row_sel;
			begin : sv2v_autoblock_34
				reg signed [31:0] i;
				for (i = 0; i < NUM_ENTRIES; i = i + 1)
					begin
						r_rd_pop[((NUM_ENTRIES - 1) - i) * POPW+:POPW] <= rd_pop[i];
						r_wr_pop[((NUM_ENTRIES - 1) - i) * POPW+:POPW] <= wr_pop[i];
						r_rd_xpop[i] <= rd_xpop[i];
						r_wr_xpop[i] <= wr_xpop[i];
					end
			end
			r_ap_snap <= w_ap_bank;
		end
	assign w_col_pend = |r_rd_col_q || |r_wr_col_q;
	wire w_act_gate_live;
	wire w_act_gate_1b;
	assign w_act_gate_live = (((!w_rfc_pick_blk && !w_ref_inflight) && tfaw_ok_i[RK0]) && trrd_ok_i[RK0]) && w_trrd_ls_ok;
	assign w_act_gate_1b = (((!w_rfc_1b_blk && !w_ref_inflight) && tfaw_ok_i[RK0]) && trrd_ok_i[RK0]) && w_trrd_ls_ok;
	wire w_rd_turn_live;
	wire w_wr_turn_live;
	assign w_rd_turn_live = (twtr_ok_i && !w_rd_turn_block) && !(w_fire_out && r_do_wr);
	assign w_wr_turn_live = (trtw_ok_i && !w_wr_turn_block) && !(w_fire_out && r_do_rd);
	reg [NUM_ENTRIES - 1:0] w_rd_x_act;
	reg [NUM_ENTRIES - 1:0] w_rd_x_pre;
	reg [NUM_ENTRIES - 1:0] w_rd_x_col;
	reg [NUM_ENTRIES - 1:0] w_wr_x_act;
	reg [NUM_ENTRIES - 1:0] w_wr_x_pre;
	reg [NUM_ENTRIES - 1:0] w_wr_x_col;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_35
			reg signed [31:0] j;
			for (j = 0; j < NUM_ENTRIES; j = j + 1)
				begin : sv2v_autoblock_36
					reg [BKW - 1:0] rb;
					reg [BKW - 1:0] wb;
					reg rd_act_b;
					reg rd_pre_b;
					reg rd_col_b;
					reg wr_act_b;
					reg wr_pre_b;
					reg wr_col_b;
					reg [ROW_WIDTH - 1:0] rr;
					reg [ROW_WIDTH - 1:0] wr;
					reg rd_col_bx;
					reg wr_col_bx;
					reg rd_xdir_row;
					reg wr_xdir_row;
					rb = f_bank(rd_sch_bank_i, sv2v_cast_E6D00_signed(j));
					wb = f_bank(wr_sch_bank_i, sv2v_cast_E6D00_signed(j));
					rd_act_b = (rd_act_f && (rb == rd_act_bank)) || (wr_act_f && (rb == wr_act_bank));
					rd_pre_b = (rd_pre_f && (rb == rd_pre_bank)) || (wr_pre_f && (rb == wr_pre_bank));
					rd_col_b = (rd_col_f && (rb == rd_col_bank)) || (wr_col_f && (rb == wr_col_bank));
					wr_act_b = (rd_act_f && (wb == rd_act_bank)) || (wr_act_f && (wb == wr_act_bank));
					wr_pre_b = (rd_pre_f && (wb == rd_pre_bank)) || (wr_pre_f && (wb == wr_pre_bank));
					wr_col_b = (rd_col_f && (wb == rd_col_bank)) || (wr_col_f && (wb == wr_col_bank));
					rr = f_row(rd_sch_row_i, sv2v_cast_E6D00_signed(j));
					wr = f_row(wr_sch_row_i, sv2v_cast_E6D00_signed(j));
					rd_col_bx = ((rd_col_f && (rb == rd_col_bank)) && !(AP_GUARD_SAME_ROW && (rr == rd_col_row))) || ((wr_col_f && (rb == wr_col_bank)) && !(AP_GUARD_SAME_ROW && (rr == wr_col_row)));
					wr_col_bx = ((rd_col_f && (wb == rd_col_bank)) && !(AP_GUARD_SAME_ROW && (wr == rd_col_row))) || ((wr_col_f && (wb == wr_col_bank)) && !(AP_GUARD_SAME_ROW && (wr == wr_col_row)));
					rd_xdir_row = (RD_PRIO && r_dir_w) && r_bk_wr_dmd[rb];
					wr_xdir_row = (RD_PRIO && !r_dir_w) && r_bk_rd_dmd[wb];
					w_rd_x_act[j] = rd_act_b || rd_xdir_row;
					w_wr_x_act[j] = wr_act_b || wr_xdir_row;
					w_rd_x_pre[j] = ((rd_act_b || rd_pre_b) || rd_col_b) || rd_xdir_row;
					w_wr_x_pre[j] = ((wr_act_b || wr_pre_b) || wr_col_b) || wr_xdir_row;
					w_rd_x_col[j] = ((((rd_act_b || rd_pre_b) || (rd_col_bx && r_ap_snap[rb])) || w_tccd_1b_block) || (rd_col_f && (rd_col_s == sv2v_cast_E6D00_signed(j)))) || (RD_PRIO && r_dir_w);
					w_wr_x_col[j] = ((((wr_act_b || wr_pre_b) || (wr_col_bx && r_ap_snap[wb])) || w_tccd_1b_block) || (wr_col_f && (wr_col_s == sv2v_cast_E6D00_signed(j)))) || (RD_PRIO && !r_dir_w);
				end
		end
	end
	reg [NUM_ENTRIES - 1:0] w_oh_rd_col;
	reg [NUM_ENTRIES - 1:0] w_oh_wr_col;
	reg [NUM_ENTRIES - 1:0] w_oh_rd_act;
	reg [NUM_ENTRIES - 1:0] w_oh_wr_act;
	reg [NUM_ENTRIES - 1:0] w_oh_rd_pre;
	reg [NUM_ENTRIES - 1:0] w_oh_wr_pre;
	always @(*) begin
		if (_sv2v_0)
			;
		w_oh_rd_col = oh_sel(r_col_sel, (r_rd_col_q & rd_sch_valid_i) & ~w_rd_x_col, r_rd_older, r_rd_pop);
		w_oh_wr_col = oh_sel(r_col_sel, (r_wr_col_q & wr_sch_valid_i) & ~w_wr_x_col, r_wr_older, r_wr_pop);
		w_oh_rd_act = oh_sel(r_row_sel, (r_rd_act_q & rd_sch_valid_i) & ~w_rd_x_act, r_rd_older, r_rd_pop);
		w_oh_wr_act = oh_sel(r_row_sel, (r_wr_act_q & wr_sch_valid_i) & ~w_wr_x_act, r_wr_older, r_wr_pop);
		w_oh_rd_pre = oh_oldest((r_rd_pre_q & rd_sch_valid_i) & ~w_rd_x_pre, r_rd_older);
		w_oh_wr_pre = oh_oldest((r_wr_pre_q & wr_sch_valid_i) & ~w_wr_x_pre, r_wr_older);
		w_sel_rd_col_f = |w_oh_rd_col;
		w_sel_rd_col_s = f_enc(w_oh_rd_col);
		w_sel_wr_col_f = |w_oh_wr_col;
		w_sel_wr_col_s = f_enc(w_oh_wr_col);
		w_sel_rd_act_f = |w_oh_rd_act;
		w_sel_rd_act_s = f_enc(w_oh_rd_act);
		w_sel_wr_act_f = |w_oh_wr_act;
		w_sel_wr_act_s = f_enc(w_oh_wr_act);
		w_sel_rd_pre_f = |w_oh_rd_pre;
		w_sel_rd_pre_s = f_enc(w_oh_rd_pre);
		w_sel_wr_pre_f = |w_oh_wr_pre;
		w_sel_wr_pre_s = f_enc(w_oh_wr_pre);
		if (!w_act_gate_1b) begin
			w_sel_rd_act_f = 1'b0;
			w_sel_wr_act_f = 1'b0;
		end
	end
	reg w_rd_ylast;
	reg w_wr_ylast;
	always @(*) begin
		if (_sv2v_0)
			;
		w_rd_ylast = ((CLOSE_ON_DRAIN && (r_col_sel == 2'd0)) && drain_close_ok_i[f_bank(rd_sch_bank_i, w_sel_rd_col_s)]) && (r_rd_xpop[w_sel_rd_col_s] == sv2v_cast_15CC9_signed(0));
		begin : sv2v_autoblock_37
			reg signed [31:0] j;
			for (j = 0; j < NUM_ENTRIES; j = j + 1)
				if (((((rd_sch_valid_i[j] || rd_sch_pend_i[j]) && (j != sv2v_cast_32_signed(w_sel_rd_col_s))) && (f_bank(rd_sch_bank_i, sv2v_cast_E6D00_signed(j)) == f_bank(rd_sch_bank_i, w_sel_rd_col_s))) && (f_row(rd_sch_row_i, sv2v_cast_E6D00_signed(j)) == f_row(rd_sch_row_i, w_sel_rd_col_s))) && !r_rd_older[(j * NUM_ENTRIES) + sv2v_cast_32_signed(w_sel_rd_col_s)])
					w_rd_ylast = 1'b0;
		end
	end
	always @(*) begin
		if (_sv2v_0)
			;
		w_wr_ylast = ((CLOSE_ON_DRAIN && (r_col_sel == 2'd0)) && drain_close_ok_i[f_bank(wr_sch_bank_i, w_sel_wr_col_s)]) && (r_wr_xpop[w_sel_wr_col_s] == sv2v_cast_15CC9_signed(0));
		begin : sv2v_autoblock_38
			reg signed [31:0] j;
			for (j = 0; j < NUM_ENTRIES; j = j + 1)
				if (((((wr_sch_valid_i[j] || wr_sch_pend_i[j]) && (j != sv2v_cast_32_signed(w_sel_wr_col_s))) && (f_bank(wr_sch_bank_i, sv2v_cast_E6D00_signed(j)) == f_bank(wr_sch_bank_i, w_sel_wr_col_s))) && (f_row(wr_sch_row_i, sv2v_cast_E6D00_signed(j)) == f_row(wr_sch_row_i, w_sel_wr_col_s))) && !r_wr_older[(j * NUM_ENTRIES) + sv2v_cast_32_signed(w_sel_wr_col_s)])
					w_wr_ylast = 1'b0;
		end
	end
	always @(posedge aclk or negedge aresetn)
		if (!aresetn) begin
			rd_col_f <= 1'b0;
			wr_col_f <= 1'b0;
			rd_act_f <= 1'b0;
			wr_act_f <= 1'b0;
			rd_pre_f <= 1'b0;
			wr_pre_f <= 1'b0;
			rd_col_ap <= 1'b0;
			wr_col_ap <= 1'b0;
		end
		else if (w_out_ready) begin
			rd_col_f <= w_sel_rd_col_f;
			rd_col_s <= w_sel_rd_col_s;
			wr_col_f <= w_sel_wr_col_f;
			wr_col_s <= w_sel_wr_col_s;
			rd_col_ap <= r_ap_snap[f_bank_oh(rd_sch_bank_i, w_oh_rd_col)] || (PREPICK_AP_LAST && w_rd_ylast);
			wr_col_ap <= r_ap_snap[f_bank_oh(wr_sch_bank_i, w_oh_wr_col)] || (PREPICK_AP_LAST && w_wr_ylast);
			rd_act_f <= w_sel_rd_act_f;
			rd_act_s <= w_sel_rd_act_s;
			wr_act_f <= w_sel_wr_act_f;
			wr_act_s <= w_sel_wr_act_s;
			rd_pre_f <= w_sel_rd_pre_f;
			rd_pre_s <= w_sel_rd_pre_s;
			wr_pre_f <= w_sel_wr_pre_f;
			wr_pre_s <= w_sel_wr_pre_s;
			rd_col_bank <= f_bank_oh(rd_sch_bank_i, w_oh_rd_col);
			rd_col_col <= f_col_oh(rd_sch_col_i, w_oh_rd_col);
			rd_col_row <= f_row_oh(rd_sch_row_i, w_oh_rd_col);
			wr_col_bank <= f_bank_oh(wr_sch_bank_i, w_oh_wr_col);
			wr_col_col <= f_col_oh(wr_sch_col_i, w_oh_wr_col);
			wr_col_row <= f_row_oh(wr_sch_row_i, w_oh_wr_col);
			rd_act_bank <= f_bank_oh(rd_sch_bank_i, w_oh_rd_act);
			rd_act_row <= f_row_oh(rd_sch_row_i, w_oh_rd_act);
			wr_act_bank <= f_bank_oh(wr_sch_bank_i, w_oh_wr_act);
			wr_act_row <= f_row_oh(wr_sch_row_i, w_oh_wr_act);
			rd_pre_bank <= f_bank_oh(rd_sch_bank_i, w_oh_rd_pre);
			wr_pre_bank <= f_bank_oh(wr_sch_bank_i, w_oh_wr_pre);
		end
	localparam signed [31:0] OCCW = $clog2(NUM_ENTRIES + 1);
	reg [OCCW - 1:0] w_wr_occ;
	function automatic signed [OCCW - 1:0] sv2v_cast_002A9_signed;
		input reg signed [OCCW - 1:0] inp;
		sv2v_cast_002A9_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		w_wr_occ = 1'sb0;
		begin : sv2v_autoblock_39
			reg signed [31:0] i;
			for (i = 0; i < NUM_ENTRIES; i = i + 1)
				if (wr_sch_valid_i[i])
					w_wr_occ = w_wr_occ + sv2v_cast_002A9_signed(1);
		end
	end
	reg r_dir_rr;
	localparam signed [31:0] WR_BATCH_W = 8;
	reg r_wr_drain;
	reg [7:0] r_wr_batch_cnt;
	reg r_rd_owed;
	wire w_wr_col_fire;
	wire w_rd_col_fire;
	wire w_batch_done;
	assign w_wr_col_fire = w_fire_out && r_do_wr;
	assign w_rd_col_fire = w_fire_out && r_do_rd;
	assign w_batch_done = ((r_wr_drain && w_wr_col_fire) && (sched_wr_batch_max_i != 8'd0)) && (r_wr_batch_cnt >= (sched_wr_batch_max_i - 8'd1));
	function automatic [7:0] sv2v_cast_8;
		input reg [7:0] inp;
		sv2v_cast_8 = inp;
	endfunction
	always @(posedge aclk or negedge aresetn)
		if (!aresetn) begin
			r_wr_drain <= 1'b0;
			r_wr_batch_cnt <= 1'sb0;
			r_rd_owed <= 1'b0;
		end
		else begin
			if (w_rd_col_fire)
				r_rd_owed <= 1'b0;
			if (sched_wr_high_wm_i == 8'd0) begin
				r_wr_drain <= 1'b0;
				r_wr_batch_cnt <= 1'sb0;
				r_rd_owed <= 1'b0;
			end
			else if (w_batch_done) begin
				r_wr_drain <= 1'b0;
				r_wr_batch_cnt <= 1'sb0;
				r_rd_owed <= 1'b1;
			end
			else if (sv2v_cast_8(w_wr_occ) <= sched_wr_low_wm_i) begin
				r_wr_drain <= 1'b0;
				r_wr_batch_cnt <= 1'sb0;
			end
			else if ((sv2v_cast_8(w_wr_occ) >= sched_wr_high_wm_i) && !r_rd_owed) begin
				r_wr_drain <= 1'b1;
				if (w_wr_col_fire)
					r_wr_batch_cnt <= r_wr_batch_cnt + 1'b1;
			end
			else if (r_wr_drain && w_wr_col_fire)
				r_wr_batch_cnt <= r_wr_batch_cnt + 1'b1;
		end
	localparam signed [31:0] RPW = 12;
	reg r_wr_starved;
	reg r_own_stalled;
	reg r_burst_done;
	wire w_rd_live_any;
	wire w_wr_live_any;
	reg w_dir_nxt;
	assign w_rd_live_any = |(rd_sch_valid_i | rd_sch_pend_i);
	assign w_wr_live_any = |(wr_sch_valid_i | wr_sch_pend_i);
	always @(*) begin
		if (_sv2v_0)
			;
		w_dir_nxt = r_dir_w;
		if (!r_dir_w) begin
			if (w_wr_live_any && ((r_wr_starved || !w_rd_live_any) || r_own_stalled))
				w_dir_nxt = 1'b1;
		end
		else if (w_rd_live_any && ((r_burst_done || !w_wr_live_any) || r_own_stalled))
			w_dir_nxt = 1'b0;
	end
	function automatic signed [11:0] sv2v_cast_12_signed;
		input reg signed [11:0] inp;
		sv2v_cast_12_signed = inp;
	endfunction
	function automatic signed [7:0] sv2v_cast_8_signed;
		input reg signed [7:0] inp;
		sv2v_cast_8_signed = inp;
	endfunction
	generate
		if (RD_PRIO) begin : g_rd_prio
			reg [11:0] r_wr_wait;
			reg [11:0] r_own_idle;
			reg [7:0] r_dir_cols;
			always @(posedge aclk or negedge aresetn)
				if (!aresetn) begin
					r_dir_w <= 1'b0;
					r_wr_wait <= 1'sb0;
					r_own_idle <= 1'sb0;
					r_dir_cols <= 1'sb0;
					r_wr_starved <= 1'b0;
					r_own_stalled <= 1'b0;
					r_burst_done <= 1'b0;
				end
				else begin
					r_dir_w <= w_dir_nxt;
					if (w_wr_col_fire || !w_wr_live_any)
						r_wr_wait <= 1'sb0;
					else if (r_wr_wait != {RPW {1'b1}})
						r_wr_wait <= r_wr_wait + 1'b1;
					r_wr_starved <= (RD_PRIO_WR_STARVE != 0) && (r_wr_wait >= sv2v_cast_12_signed(RD_PRIO_WR_STARVE));
					if ((w_dir_nxt != r_dir_w) || (r_dir_w ? w_wr_col_fire : w_rd_col_fire))
						r_own_idle <= 1'sb0;
					else if (r_own_idle != {RPW {1'b1}})
						r_own_idle <= r_own_idle + 1'b1;
					r_own_stalled <= (RD_PRIO_IDLE != 0) && (r_own_idle >= sv2v_cast_12_signed(RD_PRIO_IDLE));
					if (w_dir_nxt != r_dir_w)
						r_dir_cols <= 1'sb0;
					else if ((r_dir_w && w_wr_col_fire) && (r_dir_cols != 8'hff))
						r_dir_cols <= r_dir_cols + 8'd1;
					r_burst_done <= (((RD_PRIO_WR_BURST != 0) && (w_dir_nxt == r_dir_w)) && r_dir_w) && ((r_dir_cols + (w_wr_col_fire && (r_dir_cols != 8'hff) ? 8'd1 : 8'd0)) >= sv2v_cast_8_signed(RD_PRIO_WR_BURST));
				end
		end
		else begin : g_no_rd_prio
			wire [1:1] sv2v_tmp_945F8;
			assign sv2v_tmp_945F8 = 1'b0;
			always @(*) r_dir_w = sv2v_tmp_945F8;
			wire [1:1] sv2v_tmp_6E0DB;
			assign sv2v_tmp_6E0DB = 1'b0;
			always @(*) r_wr_starved = sv2v_tmp_6E0DB;
			wire [1:1] sv2v_tmp_C1CFB;
			assign sv2v_tmp_C1CFB = 1'b0;
			always @(*) r_own_stalled = sv2v_tmp_C1CFB;
			wire [1:1] sv2v_tmp_0CC0F;
			assign sv2v_tmp_0CC0F = 1'b0;
			always @(*) r_burst_done = sv2v_tmp_0CC0F;
			wire _unused_rp = &{1'b0, w_dir_nxt};
		end
	endgenerate
	wire w_any_pending;
	wire w_stalled;
	assign w_any_pending = |rd_sch_valid_i || |wr_sch_valid_i;
	assign w_stalled = !w_fire_out;
	always @(posedge aclk or negedge aresetn)
		if (!aresetn) begin
			stall_bp_o <= 32'h00000000;
			stall_refresh_o <= 32'h00000000;
			stall_turnaround_o <= 32'h00000000;
			stall_tccd_o <= 32'h00000000;
			stall_actlimit_o <= 32'h00000000;
			stall_banktimer_o <= 32'h00000000;
			stall_noreq_o <= 32'h00000000;
			stall_zq_o <= 32'h00000000;
		end
		else if (w_stalled) begin
			if (w_out_reject)
				stall_banktimer_o <= stall_banktimer_o + 32'h00000001;
			else if (w_out_hold)
				stall_actlimit_o <= stall_actlimit_o + 32'h00000001;
			else if (r_pick_valid)
				stall_bp_o <= stall_bp_o + 32'h00000001;
			else if (HAS_ZQ && (w_zq_busy || zq_req_i))
				stall_zq_o <= stall_zq_o + 32'h00000001;
			else if (refresh_req_i || refresh_drain_i)
				stall_refresh_o <= stall_refresh_o + 32'h00000001;
			else if (!w_any_pending)
				stall_noreq_o <= stall_noreq_o + 32'h00000001;
			else if (!twtr_ok_i || !trtw_ok_i)
				stall_turnaround_o <= stall_turnaround_o + 32'h00000001;
			else if (!tccd_ok_i)
				stall_tccd_o <= stall_tccd_o + 32'h00000001;
			else if (!tfaw_ok_i[RK0] || !trrd_ok_i[RK0])
				stall_actlimit_o <= stall_actlimit_o + 32'h00000001;
			else
				stall_banktimer_o <= stall_banktimer_o + 32'h00000001;
		end
	reg w_col_wrf;
	reg w_act_wrf;
	reg w_pre_wrf;
	always @(*) begin : sv2v_autoblock_40
		reg rr;
		rr = (w_prio_sub == 2'd1) && r_dir_rr;
		if (_sv2v_0)
			;
		w_col_wrf = (r_wr_drain || rr) || (((w_prio_sub == 2'd3) && wr_sch_age_exceed_i[wr_col_s]) && !rd_sch_age_exceed_i[rd_col_s]);
		w_act_wrf = (r_wr_drain || rr) || (((w_prio_sub == 2'd3) && wr_sch_age_exceed_i[wr_act_s]) && !rd_sch_age_exceed_i[rd_act_s]);
		w_pre_wrf = (r_wr_drain || rr) || (((w_prio_sub == 2'd3) && wr_sch_age_exceed_i[wr_pre_s]) && !rd_sch_age_exceed_i[rd_pre_s]);
		if (RD_PRIO) begin
			w_col_wrf = r_dir_w;
			w_act_wrf = r_dir_w;
			w_pre_wrf = r_dir_w;
		end
	end
	localparam signed [31:0] NPAIR = 2 * NUM_BANKS;
	localparam signed [31:0] PAIRW = (NPAIR > 1 ? $clog2(NPAIR) : 1);
	reg [NPAIR - 1:0] w2_act_req;
	reg [NPAIR - 1:0] w2_pre_req;
	reg [NPAIR - 1:0] w2_col_pend;
	wire w2_act_v;
	wire w2_pre_v;
	wire w2_dir_wr;
	assign w2_dir_wr = wr_col_f && (w_col_wrf || !rd_col_f);
	always @(*) begin
		if (_sv2v_0)
			;
		w2_act_req = 1'sb0;
		w2_pre_req = 1'sb0;
		w2_col_pend = 1'sb0;
		if (rd_act_f && w_act_gate_live)
			w2_act_req[{rd_act_bank, 1'b0}] = 1'b1;
		if (wr_act_f && w_act_gate_live)
			w2_act_req[{wr_act_bank, 1'b1}] = 1'b1;
		if (rd_pre_f)
			w2_pre_req[{rd_pre_bank, 1'b0}] = 1'b1;
		if (wr_pre_f)
			w2_pre_req[{wr_pre_bank, 1'b1}] = 1'b1;
		if (rd_col_f)
			w2_col_pend[{rd_col_bank, 1'b0}] = 1'b1;
		if (wr_col_f)
			w2_col_pend[{wr_col_bank, 1'b1}] = 1'b1;
	end
	reg r_last_was_col;
	wire w_rd_dir_ok;
	wire w_wr_dir_ok;
	assign w_rd_dir_ok = !RD_PRIO || !r_dir_w;
	assign w_wr_dir_ok = !RD_PRIO || r_dir_w;
	reg w_c_col;
	reg w_c_act;
	reg w_c_pre;
	reg [1:0] w_pick_class;
	always @(*) begin
		if (_sv2v_0)
			;
		w_c_col = rd_col_f || wr_col_f;
		w_c_act = (rd_act_f || wr_act_f) && w_act_gate_live;
		w_c_pre = rd_pre_f || wr_pre_f;
		(* full_case, parallel_case *)
		case (w_access_pref)
			2'd1: w_pick_class = (w_c_col ? 2'd1 : (w_c_act ? 2'd2 : (w_c_pre ? 2'd3 : 2'd0)));
			2'd2: w_pick_class = (w_c_act ? 2'd2 : (w_c_col ? 2'd1 : (w_c_pre ? 2'd3 : 2'd0)));
			2'd3: w_pick_class = (w_c_pre ? 2'd3 : (w_c_col ? 2'd1 : (w_c_act ? 2'd2 : 2'd0)));
			default: w_pick_class = ((r_last_was_col && w_c_act) && !(w_dual && w2_act_v) ? 2'd2 : ((r_last_was_col && w_c_pre) && !(w_dual && (w2_act_v || w2_pre_v)) ? 2'd3 : (w_c_col ? 2'd1 : (w_c_act ? 2'd2 : (w_c_pre ? 2'd3 : 2'd0)))));
		endcase
	end
	reg w_any_active;
	reg w_rfsh_pre_found;
	wire w_ref_safe;
	reg [BKW - 1:0] w_rfsh_pre_bank;
	always @(*) begin
		if (_sv2v_0)
			;
		w_any_active = |r_bank_row_active[RK0 * NUM_BANKS+:NUM_BANKS];
		w_rfsh_pre_found = 1'b0;
		w_rfsh_pre_bank = 1'sb0;
		begin : sv2v_autoblock_41
			reg signed [31:0] j;
			for (j = NUM_BANKS - 1; j >= 0; j = j - 1)
				if ((r_bank_row_active[(RK0 * NUM_BANKS) + j] && r_bank_pre_ready[(RK0 * NUM_BANKS) + j]) && !(REF_EARLY ? w_guarded_drain_rf[j] : w_guarded_drain[j])) begin
					w_rfsh_pre_found = 1'b1;
					w_rfsh_pre_bank = sv2v_cast_1D528_signed(j);
				end
		end
	end
	assign w_ref_safe = (((((!w_any_active && !w_inflight_preact) && (r_guard0 == {NUM_BANKS {1'sb0}})) && (r_guard1 == {NUM_BANKS {1'sb0}})) && !w_rfc_busy) && !r_grant) && !r_maint_grant;
	wire w_refpb_safe;
	assign w_refpb_safe = (((((!r_bank_row_active[(RK0 * NUM_BANKS) + refresh_bank_i] && !w_inflight_preact) && (r_guard0 == {NUM_BANKS {1'sb0}})) && (r_guard1 == {NUM_BANKS {1'sb0}})) && !w_rfc_busy) && !r_grant) && !r_maint_grant;
	wire w_maint_safe;
	assign w_maint_safe = (((((((!w_any_active && !w_inflight_preact) && (r_guard0 == {NUM_BANKS {1'sb0}})) && (r_guard1 == {NUM_BANKS {1'sb0}})) && !w_rfc_busy) && !w_zq_busy) && !r_grant) && !r_maint_grant) && !(HAS_ZQ && r_zq_grant);
	wire w_zq_safe;
	assign w_zq_safe = ((((((!w_any_active && !w_inflight_preact) && (r_guard0 == {NUM_BANKS {1'sb0}})) && (r_guard1 == {NUM_BANKS {1'sb0}})) && !w_rfc_busy) && !w_zq_busy) && !r_grant) && !r_maint_grant;
	reg [4:0] w_op;
	reg [BKW - 1:0] w_bank;
	reg [ROW_WIDTH - 1:0] w_row;
	reg [COL_WIDTH - 1:0] w_col;
	reg w_ap_out;
	reg w_valid;
	reg w_do_act;
	reg w_do_rd;
	reg w_do_wr;
	reg w_do_pre;
	reg w_grant;
	reg w_do_to_pre;
	reg w_zq_grant;
	reg w_maint_grant;
	reg w_wr_commit;
	reg w_rd_issue;
	reg [PTRW - 1:0] w_commit_slot;
	reg [PTRW - 1:0] w_issue_slot;
	always @(*) begin
		if (_sv2v_0)
			;
		w_op = 5'h00;
		w_bank = 1'sb0;
		w_row = 1'sb0;
		w_col = 1'sb0;
		w_ap_out = 1'b0;
		w_valid = 1'b0;
		w_do_act = 1'b0;
		w_do_rd = 1'b0;
		w_do_wr = 1'b0;
		w_do_pre = 1'b0;
		w_do_to_pre = 1'b0;
		w_grant = 1'b0;
		w_zq_grant = 1'b0;
		w_maint_grant = 1'b0;
		w_wr_commit = 1'b0;
		w_rd_issue = 1'b0;
		w_commit_slot = 1'sb0;
		w_issue_slot = 1'sb0;
		if (!init_done_i) begin
			if (init_cmd_valid_i) begin
				w_valid = 1'b1;
				w_op = init_cmd_op_i;
				w_bank = init_cmd_bank_i;
				w_row = init_cmd_row_i;
			end
		end
		else if (HAS_ZQ && (w_zq_busy || (r_pick_valid && r_zq_grant)))
			w_valid = 1'b0;
		else if (refresh_req_i || refresh_drain_i) begin
			if (refresh_kind_i) begin
				if (r_bank_row_active[(RK0 * NUM_BANKS) + refresh_bank_i]) begin
					if (r_bank_pre_ready[(RK0 * NUM_BANKS) + refresh_bank_i] && !w_guarded[refresh_bank_i]) begin
						w_valid = 1'b1;
						w_op = 5'h06;
						w_bank = refresh_bank_i;
						w_do_pre = 1'b1;
					end
				end
				else if (w_refpb_safe) begin
					w_valid = 1'b1;
					w_op = 5'h09;
					w_bank = refresh_bank_i;
					w_grant = 1'b1;
				end
			end
			else if (w_any_active) begin
				if (w_rfsh_pre_found) begin
					w_valid = 1'b1;
					w_op = 5'h06;
					w_bank = w_rfsh_pre_bank;
					w_do_pre = 1'b1;
				end
			end
			else if (w_ref_safe) begin
				w_valid = 1'b1;
				w_op = 5'h08;
				w_grant = 1'b1;
			end
		end
		else if (HAS_ZQ && zq_req_i) begin
			if (w_any_active) begin
				if (w_rfsh_pre_found) begin
					w_valid = 1'b1;
					w_op = 5'h06;
					w_bank = w_rfsh_pre_bank;
					w_do_pre = 1'b1;
				end
			end
			else if (w_zq_safe) begin
				w_valid = 1'b1;
				w_op = 5'h0b;
				w_zq_grant = 1'b1;
			end
		end
		else if (maint_req_i && w_maint_safe) begin
			w_valid = 1'b1;
			w_op = maint_op_i;
			w_bank = maint_bank_i;
			w_row = maint_row_i;
			w_col = maint_col_i;
			w_maint_grant = 1'b1;
		end
		else if ((((((w_pick_class == 2'd1) && rd_col_f) && rd_issue_ready_i) && w_rd_turn_live) && w_rd_dir_ok) && !(((w_col_wrf && wr_col_f) && wr_commit_ready_i) && w_wr_turn_live)) begin
			w_bank = rd_col_bank;
			w_col = rd_col_col;
			w_row = rd_col_row;
			w_valid = 1'b1;
			w_op = (rd_col_ap ? 5'h03 : 5'h02);
			w_ap_out = rd_col_ap;
			w_do_rd = 1'b1;
			w_rd_issue = 1'b1;
			w_issue_slot = rd_col_s;
		end
		else if (((((w_pick_class == 2'd1) && wr_col_f) && wr_commit_ready_i) && w_wr_turn_live) && w_wr_dir_ok) begin
			w_bank = wr_col_bank;
			w_col = wr_col_col;
			w_row = wr_col_row;
			w_valid = 1'b1;
			w_op = (wr_col_ap ? 5'h05 : 5'h04);
			w_ap_out = wr_col_ap;
			w_do_wr = 1'b1;
			w_wr_commit = 1'b1;
			w_commit_slot = wr_col_s;
		end
		else if ((((w_pick_class == 2'd2) && rd_act_f) && w_act_gate_live) && !(w_act_wrf && wr_act_f)) begin
			w_valid = 1'b1;
			w_op = 5'h01;
			w_bank = rd_act_bank;
			w_row = rd_act_row;
			w_do_act = 1'b1;
		end
		else if (((w_pick_class == 2'd2) && wr_act_f) && w_act_gate_live) begin
			w_valid = 1'b1;
			w_op = 5'h01;
			w_bank = wr_act_bank;
			w_row = wr_act_row;
			w_do_act = 1'b1;
		end
		else if (((w_pick_class == 2'd3) && rd_pre_f) && !(w_pre_wrf && wr_pre_f)) begin
			w_valid = 1'b1;
			w_op = 5'h06;
			w_bank = rd_pre_bank;
			w_do_pre = 1'b1;
		end
		else if ((w_pick_class == 2'd3) && wr_pre_f) begin
			w_valid = 1'b1;
			w_op = 5'h06;
			w_bank = wr_pre_bank;
			w_do_pre = 1'b1;
		end
		else if (((timeout_pre_req_i && r_bank_row_active[(RK0 * NUM_BANKS) + timeout_pre_bank_i]) && r_bank_pre_ready[(RK0 * NUM_BANKS) + timeout_pre_bank_i]) && !w_guarded_to[timeout_pre_bank_i]) begin
			w_valid = 1'b1;
			w_op = 5'h06;
			w_bank = timeout_pre_bank_i;
			w_do_pre = 1'b1;
			w_do_to_pre = 1'b1;
		end
	end
	wire w_dmd_reach;
	wire w_act_pick_rd;
	wire w_act_pick_vld;
	wire w_pre_pick_rd;
	wire w_pre_pick_vld;
	assign w_dmd_reach = (((init_done_i && !(HAS_ZQ && w_zq_busy)) && !(refresh_req_i || refresh_drain_i)) && !(HAS_ZQ && zq_req_i)) && !(maint_req_i && w_maint_safe);
	assign w_act_pick_vld = ((w_dmd_reach && (w_pick_class == 2'd2)) && w_act_gate_live) && (rd_act_f || wr_act_f);
	assign w_act_pick_rd = rd_act_f && !(w_act_wrf && wr_act_f);
	assign w_pre_pick_vld = (w_dmd_reach && (w_pick_class == 2'd3)) && (rd_pre_f || wr_pre_f);
	assign w_pre_pick_rd = rd_pre_f && !(w_pre_wrf && wr_pre_f);
	assign w_act_pick = (w_act_pick_vld ? sv2v_cast_A03D0_signed(1) << (w_act_pick_rd ? rd_act_bank : wr_act_bank) : {NUM_BANKS {1'sb0}});
	assign w_pick_row = (w_act_pick_rd ? rd_act_row : wr_act_row);
	assign w_pre_pick = (w_pre_pick_vld ? sv2v_cast_A03D0_signed(1) << (w_pre_pick_rd ? rd_pre_bank : wr_pre_bank) : {NUM_BANKS {1'sb0}});
	wire w2_load_en;
	wire w2_pick_act;
	wire w2_core_ok;
	wire w2_r_act;
	wire [PAIRW - 1:0] w2_pick_pair;
	wire [NUM_BANKS - 1:0] w2_closing;
	assign w2_load_en = (w_dual && w_dmd_reach) && (w_pick_class == 2'd1);
	assign w2_pre = !w2_pick_act;
	function automatic [BKW - 1:0] sv2v_cast_1D528;
		input reg [BKW - 1:0] inp;
		sv2v_cast_1D528 = inp;
	endfunction
	assign w2_bank = sv2v_cast_1D528(w2_pick_pair >> 1);
	assign w2_row = (w2_pick_act ? (w2_pick_pair[0] ? wr_act_row : rd_act_row) : {ROW_WIDTH {1'sb0}});
	assign w2_act_pick = (w2_load && !w2_pre ? sv2v_cast_A03D0_signed(1) << w2_bank : {NUM_BANKS {1'sb0}});
	assign w2_pre_pick = (w2_load && w2_pre ? sv2v_cast_A03D0_signed(1) << w2_bank : {NUM_BANKS {1'sb0}});
	assign w2_core_ok = (((!maint_busy_i && !w_zq_busy) && !(refresh_req_i || refresh_drain_i)) && !(HAS_ZQ && zq_req_i)) && !(r_pick_valid && (r_bank == r2_bank));
	assign w2_closing = (CLOSE_ON_DRAIN ? r_ap_closing : {NUM_BANKS {1'sb0}}) | r_pre_closing;
	generate
		if (DUAL_ISSUE) begin : g_lane2
			localparam signed [31:0] sv2v_uu_u_row_lane_NUM_BANKS = NUM_BANKS;
			localparam signed [31:0] sv2v_uu_u_row_lane_NPAIR = 2 * sv2v_uu_u_row_lane_NUM_BANKS;
			localparam [sv2v_uu_u_row_lane_NPAIR - 1:0] sv2v_uu_u_row_lane_ext_aged_i_0 = 1'sb0;
			localparam [sv2v_uu_u_row_lane_NPAIR - 1:0] sv2v_uu_u_row_lane_ext_below_i_0 = 1'sb0;
			mc_row_lane #(
				.NUM_BANKS(NUM_BANKS),
				.ACT_SAME_DIR(1'b1)
			) u_row_lane(
				.aclk(aclk),
				.aresetn(aresetn),
				.en_i(w_dual),
				.act_req_i(w2_act_req),
				.pre_req_i(w2_pre_req),
				.col_pend_i(w2_col_pend),
				.ride_wr_i(w2_dir_wr),
				.load_en_i(w2_load_en),
				.aged_i(sv2v_uu_u_row_lane_ext_aged_i_0),
				.below_i(sv2v_uu_u_row_lane_ext_below_i_0),
				.upd_i(w_out_ready),
				.bank_row_active_i(bank_row_active_i[RK0 * NUM_BANKS+:NUM_BANKS]),
				.bank_act_ready_i(bank_act_ready_i[RK0 * NUM_BANKS+:NUM_BANKS]),
				.bank_pre_ready_i(bank_pre_ready_i[RK0 * NUM_BANKS+:NUM_BANKS]),
				.closing_i(w2_closing),
				.tfaw_ok_i(tfaw_ok_i[RK0]),
				.trrd_ok_i(trrd_ok_i[RK0]),
				.rfc_busy_i(w_rfc_busy),
				.core_ok_i(w2_core_ok),
				.core_fire_i((cmd_ready_i && r_pick_valid) && (r_do_rd || r_do_wr)),
				.ride_any_o(),
				.ride_act_o(w2_act_v),
				.ride_pre_o(w2_pre_v),
				.load_o(w2_load),
				.pick_onehot_o(),
				.pick_pair_o(w2_pick_pair),
				.pick_act_o(w2_pick_act),
				.vld_o(r2_valid),
				.pair_o(),
				.bank_o(r2_bank),
				.act_o(w2_r_act),
				.fire_o(w2_fire),
				.act_fire_o(row2_act_o),
				.pre_fire_o(row2_pre_o),
				.hold_o(w2_hold)
			);
			assign r2_pre = !w2_r_act;
			always @(posedge aclk or negedge aresetn)
				if (!aresetn)
					r2_row <= 1'sb0;
				else if (!w2_hold && w_out_ready)
					r2_row <= w2_row;
		end
		else begin : g_no_lane2
			assign w2_act_v = 1'b0;
			assign w2_pre_v = 1'b0;
			assign w2_load = 1'b0;
			assign w2_pick_pair = 1'sb0;
			assign w2_pick_act = 1'b0;
			assign w2_r_act = 1'b0;
			assign r2_valid = 1'b0;
			assign r2_bank = 1'sb0;
			wire [ROW_WIDTH:1] sv2v_tmp_E7E54;
			assign sv2v_tmp_E7E54 = 1'sb0;
			always @(*) r2_row = sv2v_tmp_E7E54;
			assign r2_pre = 1'b0;
			assign w2_fire = 1'b0;
			assign w2_hold = 1'b0;
			assign row2_act_o = 1'b0;
			assign row2_pre_o = 1'b0;
		end
	endgenerate
	assign row2_bank_o = r2_bank;
	assign row2_row_o = r2_row;
	always @(posedge aclk or negedge aresetn)
		if (!aresetn)
			r_dir_rr <= 1'b0;
		else if (w_fire_out && (((r_do_rd || r_do_wr) || r_do_act) || r_do_pre))
			r_dir_rr <= ~r_dir_rr;
	always @(posedge aclk or negedge aresetn)
		if (!aresetn)
			r_last_was_col <= 1'b0;
		else if ((w_out_ready && w_valid) && (((w_do_rd || w_do_wr) || w_do_act) || w_do_pre))
			r_last_was_col <= w_do_rd || w_do_wr;
	always @(posedge aclk or negedge aresetn)
		if (!aresetn) begin
			r_pick_valid <= 1'b0;
			r_do_act <= 1'b0;
			r_do_rd <= 1'b0;
			r_do_wr <= 1'b0;
			r_do_pre <= 1'b0;
			r_do_to_pre <= 1'b0;
			r_grant <= 1'b0;
			r_maint_grant <= 1'b0;
			r_zq_grant <= 1'b0;
			r_wr_commit <= 1'b0;
			r_rd_issue <= 1'b0;
			r_cmd_extra <= 1'sb0;
		end
		else if (w_out_ready) begin
			r_pick_valid <= w_valid;
			r_op <= w_op;
			r_bank <= w_bank;
			r_row <= w_row;
			r_col_out <= w_col;
			r_ap_out <= w_ap_out;
			r_do_act <= w_do_act;
			r_do_rd <= w_do_rd;
			r_do_wr <= w_do_wr;
			r_do_pre <= w_do_pre;
			r_do_to_pre <= w_do_to_pre;
			r_grant <= w_grant;
			r_maint_grant <= w_maint_grant;
			r_zq_grant <= w_zq_grant;
			r_cmd_extra <= (w_maint_grant ? maint_extra_i : {MAINT_EXTRA_WIDTH {1'sb0}});
			r_wr_commit <= w_wr_commit;
			r_commit_slot <= w_commit_slot;
			r_rd_issue <= w_rd_issue;
			r_issue_slot <= w_issue_slot;
		end
	assign cmd_valid_o = r_pick_valid && w_out_safe;
	assign cmd_timeout_pre_o = r_do_pre && r_do_to_pre;
	assign cmd_op_o = (r_do_rd ? (w_ap_fire ? 5'h03 : 5'h02) : (r_do_wr ? (w_ap_fire ? 5'h05 : 5'h04) : r_op));
	function automatic signed [RKW - 1:0] sv2v_cast_6B7F8_signed;
		input reg signed [RKW - 1:0] inp;
		sv2v_cast_6B7F8_signed = inp;
	endfunction
	assign cmd_rank_o = sv2v_cast_6B7F8_signed(RK0);
	assign cmd_bank_o = r_bank;
	assign cmd_row_o = r_row;
	assign cmd_col_o = r_col_out;
	assign cmd_ap_o = w_ap_fire;
	assign cmd_extra_o = r_cmd_extra;
	assign evt_act_o = w_fire_out && r_do_act;
	assign evt_rd_o = w_fire_out && r_do_rd;
	assign evt_wr_o = w_fire_out && r_do_wr;
	assign evt_pre_o = w_fire_out && r_do_pre;
	assign evt_ap_o = w_ap_fire;
	assign evt_rank_o = sv2v_cast_6B7F8_signed(RK0);
	assign evt_bank_o = r_bank;
	assign evt_row_o = r_row;
	assign wr_commit_valid_o = w_fire_out && r_wr_commit;
	assign wr_commit_slot_o = r_commit_slot;
	assign rd_issue_valid_o = w_fire_out && r_rd_issue;
	assign rd_issue_slot_o = r_issue_slot;
	assign refresh_grant_o = w_fire_out && r_grant;
	assign zq_grant_o = (HAS_ZQ ? w_fire_out && r_zq_grant : 1'b0);
	assign maint_grant_o = w_fire_out && r_maint_grant;
	always @(posedge aclk or negedge aresetn)
		if (!aresetn) begin
			r_guard0 <= 1'sb0;
			r_guard1 <= 1'sb0;
			r_ap_closing <= 1'sb0;
			r_pre_closing <= 1'sb0;
			r_actsh_vld <= 1'sb0;
			r_actg0 <= 1'sb0;
			r_actg1 <= 1'sb0;
			begin : sv2v_autoblock_42
				reg signed [31:0] b;
				for (b = 0; b < NUM_BANKS; b = b + 1)
					r_actsh_row[b] <= 1'sb0;
			end
			r_wrfire0 <= 1'b0;
			r_wrfire1 <= 1'b0;
			r_rdfire0 <= 1'b0;
			r_rdfire1 <= 1'b0;
			r_apguard0 <= 1'sb0;
			r_apguard1 <= 1'sb0;
			r_preguard0 <= 1'sb0;
			r_preguard1 <= 1'sb0;
			r_preguard2 <= 1'sb0;
		end
		else begin
			r_guard1 <= r_guard0;
			r_ap_closing <= w_ap_fire_bank | (r_ap_closing & r_bank_row_active[RK0 * NUM_BANKS+:NUM_BANKS]);
			r_guard0 <= (w_fire_out && (((r_do_act || r_do_pre) || r_do_rd) || r_do_wr) ? sv2v_cast_A03D0_signed(1) << r_bank : {NUM_BANKS {1'sb0}}) | (w2_fire ? sv2v_cast_A03D0_signed(1) << r2_bank : {NUM_BANKS {1'sb0}});
			r_pre_closing <= ((w_fire_out && r_do_pre ? sv2v_cast_A03D0_signed(1) << r_bank : {NUM_BANKS {1'sb0}}) | (row2_pre_o ? sv2v_cast_A03D0_signed(1) << r2_bank : {NUM_BANKS {1'sb0}})) | (r_pre_closing & r_bank_row_active[RK0 * NUM_BANKS+:NUM_BANKS]);
			r_actsh_vld <= (w_fire_out && r_do_act ? sv2v_cast_A03D0_signed(1) << r_bank : {NUM_BANKS {1'sb0}}) | (row2_act_o ? sv2v_cast_A03D0_signed(1) << r2_bank : {NUM_BANKS {1'sb0}});
			if (w_fire_out && r_do_act)
				r_actsh_row[r_bank] <= r_row;
			if (row2_act_o)
				r_actsh_row[r2_bank] <= r2_row;
			r_actg1 <= r_actg0;
			r_actg0 <= (w_fire_out && r_do_act ? sv2v_cast_A03D0_signed(1) << r_bank : {NUM_BANKS {1'sb0}}) | (row2_act_o ? sv2v_cast_A03D0_signed(1) << r2_bank : {NUM_BANKS {1'sb0}});
			r_preguard2 <= r_preguard1;
			r_preguard1 <= r_preguard0;
			r_preguard0 <= (w_fire_out && r_do_pre ? sv2v_cast_A03D0_signed(1) << r_bank : {NUM_BANKS {1'sb0}}) | (row2_pre_o ? sv2v_cast_A03D0_signed(1) << r2_bank : {NUM_BANKS {1'sb0}});
			r_wrfire1 <= r_wrfire0;
			r_wrfire0 <= w_fire_out && r_do_wr;
			r_rdfire1 <= r_rdfire0;
			r_rdfire0 <= w_fire_out && r_do_rd;
			r_apguard1 <= r_apguard0;
			r_apguard0 <= 1'sb0;
			if ((w_fire_out && (r_do_rd || r_do_wr)) && w_ap_fire)
				r_apguard0 <= sv2v_cast_A03D0_signed(1) << r_bank;
		end
	always @(posedge aclk or negedge aresetn)
		if (!aresetn)
			r_rfc_cnt <= 1'sb0;
		else if (w_fire_out && r_grant)
			r_rfc_cnt <= ((r_op == 5'h09) && (t_rfc_pb_i != 8'd0) ? {8'h00, t_rfc_pb_i} : t_rfc_i);
		else if (w_rfc_busy)
			r_rfc_cnt <= r_rfc_cnt - 16'd1;
	generate
		if (REF_EARLY) begin : g_rfc_thr
			wire [15:0] w_rfc_nxt;
			assign w_rfc_nxt = (w_fire_out && r_grant ? ((r_op == 5'h09) && (t_rfc_pb_i != 8'd0) ? {8'h00, t_rfc_pb_i} : t_rfc_i) : (w_rfc_busy ? r_rfc_cnt - 16'd1 : r_rfc_cnt));
			always @(posedge aclk or negedge aresetn)
				if (!aresetn) begin
					r_rfc_gt1 <= 1'b0;
					r_rfc_gt2 <= 1'b0;
					r_rfc_gt3 <= 1'b0;
				end
				else begin
					r_rfc_gt1 <= w_rfc_nxt > 16'd1;
					r_rfc_gt2 <= w_rfc_nxt > 16'd2;
					r_rfc_gt3 <= w_rfc_nxt > 16'd3;
				end
		end
		else begin : g_no_rfc_thr
			wire [1:1] sv2v_tmp_124DB;
			assign sv2v_tmp_124DB = 1'b0;
			always @(*) r_rfc_gt1 = sv2v_tmp_124DB;
			wire [1:1] sv2v_tmp_D8CE8;
			assign sv2v_tmp_D8CE8 = 1'b0;
			always @(*) r_rfc_gt2 = sv2v_tmp_D8CE8;
			wire [1:1] sv2v_tmp_C11F9;
			assign sv2v_tmp_C11F9 = 1'b0;
			always @(*) r_rfc_gt3 = sv2v_tmp_C11F9;
		end
		if (HAS_ZQ) begin : g_zqcs_cnt
			always @(posedge aclk or negedge aresetn)
				if (!aresetn)
					r_zqcs_cnt <= 1'sb0;
				else if (w_fire_out && r_zq_grant)
					r_zqcs_cnt <= t_zqcs_i;
				else if (w_zq_busy)
					r_zqcs_cnt <= r_zqcs_cnt - 16'd1;
		end
		else begin : g_no_zqcs_cnt
			wire [16:1] sv2v_tmp_660FE;
			assign sv2v_tmp_660FE = 16'd0;
			always @(*) r_zqcs_cnt = sv2v_tmp_660FE;
		end
	endgenerate
	assign w_pick_group = (NUM_BG > 1 ? r_bank[BKW - 1-:BGW_EFF] : {BGW_EFF {1'sb0}});
	always @(posedge aclk or negedge aresetn)
		if (!aresetn) begin
			r_last_col_bg <= 1'sb0;
			r_last_act_bg <= 1'sb0;
		end
		else begin
			if (w_rd_col_fire || w_wr_col_fire)
				r_last_col_bg <= w_pick_group;
			if (w_fire_out && r_do_act)
				r_last_act_bg <= w_pick_group;
		end
	assign w_tccd_ls_ok = (w_pick_group != r_last_col_bg) || tccd_l_ok_i;
	assign w_trrd_ls_ok = (w_pick_group != r_last_act_bg) || trrd_l_ok_i;
	assign pick_group_o = w_pick_group;
	initial _sv2v_0 = 0;
endmodule
module scoria_cmd_arbiter (
	aclk,
	aresetn,
	page_policy_i,
	sched_order_mode_i,
	sched_row_sel_i,
	sched_col_sel_i,
	sched_access_pref_i,
	sched_wr_high_wm_i,
	sched_wr_batch_max_i,
	sched_wr_low_wm_i,
	sched_prio_sub_i,
	sched_qos_en_i,
	rd_sch_qos_i,
	wr_sch_qos_i,
	rd_sch_age_exceed_i,
	wr_sch_age_exceed_i,
	rd_sch_head_rel_i,
	wr_sch_head_rel_i,
	ap_mode_en_i,
	ap_close_i,
	timeout_pre_req_i,
	timeout_pre_bank_i,
	init_done_i,
	init_cmd_valid_i,
	init_cmd_op_i,
	init_cmd_bank_i,
	init_cmd_row_i,
	refresh_req_i,
	refresh_drain_i,
	refresh_kind_i,
	refresh_bank_i,
	refresh_grant_o,
	t_rfc_i,
	t_rfc_pb_i,
	zq_req_i,
	zq_grant_o,
	t_zqcs_i,
	bank_act_ready_i,
	bank_rdwr_ready_i,
	bank_pre_ready_i,
	bank_act_ready_la_i,
	bank_rdwr_ready_la_i,
	bank_pre_ready_la_i,
	bank_row_active_i,
	bank_open_row_i,
	tfaw_ok_i,
	trrd_ok_i,
	twtr_ok_i,
	trtw_ok_i,
	tccd_ok_i,
	t_ccd_i,
	wr_sch_valid_i,
	wr_sch_bank_i,
	wr_sch_row_i,
	wr_sch_col_i,
	wr_sch_older_i,
	wr_commit_ready_i,
	wr_commit_valid_o,
	wr_commit_slot_o,
	rd_sch_valid_i,
	rd_sch_bank_i,
	rd_sch_row_i,
	rd_sch_col_i,
	rd_sch_older_i,
	rd_issue_ready_i,
	rd_issue_valid_o,
	rd_issue_slot_o,
	evt_act_o,
	evt_rd_o,
	evt_wr_o,
	evt_pre_o,
	evt_ap_o,
	evt_rank_o,
	evt_bank_o,
	evt_row_o,
	cmd_valid_o,
	cmd_ready_i,
	cmd_op_o,
	cmd_rank_o,
	cmd_bank_o,
	cmd_row_o,
	cmd_col_o,
	cmd_ap_o,
	stall_bp_o,
	stall_refresh_o,
	stall_turnaround_o,
	stall_tccd_o,
	stall_actlimit_o,
	stall_banktimer_o,
	stall_noreq_o,
	stall_zq_o
);
	parameter signed [31:0] NUM_RANKS = 1;
	parameter signed [31:0] NUM_BANKS = 8;
	parameter signed [31:0] ROW_WIDTH = 14;
	parameter signed [31:0] COL_WIDTH = 10;
	parameter signed [31:0] AXI_ID_WIDTH = 8;
	parameter signed [31:0] NUM_ENTRIES = 8;
	parameter signed [31:0] AGE_WIDTH = 16;
	parameter signed [31:0] RKW = (NUM_RANKS > 1 ? $clog2(NUM_RANKS) : 1);
	parameter signed [31:0] BKW = $clog2(NUM_BANKS);
	parameter signed [31:0] PTRW = $clog2(NUM_ENTRIES);
	parameter signed [31:0] IW = AXI_ID_WIDTH;
	input wire aclk;
	input wire aresetn;
	input wire [1:0] page_policy_i;
	input wire [1:0] sched_order_mode_i;
	input wire [1:0] sched_row_sel_i;
	input wire [1:0] sched_col_sel_i;
	input wire [1:0] sched_access_pref_i;
	input wire [7:0] sched_wr_high_wm_i;
	input wire [7:0] sched_wr_batch_max_i;
	input wire [7:0] sched_wr_low_wm_i;
	input wire [1:0] sched_prio_sub_i;
	input wire sched_qos_en_i;
	input wire [(NUM_ENTRIES * 4) - 1:0] rd_sch_qos_i;
	input wire [(NUM_ENTRIES * 4) - 1:0] wr_sch_qos_i;
	input wire [NUM_ENTRIES - 1:0] rd_sch_age_exceed_i;
	input wire [NUM_ENTRIES - 1:0] wr_sch_age_exceed_i;
	input wire [AGE_WIDTH - 1:0] rd_sch_head_rel_i;
	input wire [AGE_WIDTH - 1:0] wr_sch_head_rel_i;
	input wire ap_mode_en_i;
	input wire [NUM_BANKS - 1:0] ap_close_i;
	input wire timeout_pre_req_i;
	input wire [BKW - 1:0] timeout_pre_bank_i;
	input wire init_done_i;
	input wire init_cmd_valid_i;
	input wire [4:0] init_cmd_op_i;
	input wire [BKW - 1:0] init_cmd_bank_i;
	input wire [ROW_WIDTH - 1:0] init_cmd_row_i;
	input wire refresh_req_i;
	input wire refresh_drain_i;
	input wire refresh_kind_i;
	input wire [BKW - 1:0] refresh_bank_i;
	output wire refresh_grant_o;
	input wire [15:0] t_rfc_i;
	input wire [7:0] t_rfc_pb_i;
	input wire zq_req_i;
	output wire zq_grant_o;
	input wire [15:0] t_zqcs_i;
	input wire [(NUM_RANKS * NUM_BANKS) - 1:0] bank_act_ready_i;
	input wire [(NUM_RANKS * NUM_BANKS) - 1:0] bank_rdwr_ready_i;
	input wire [(NUM_RANKS * NUM_BANKS) - 1:0] bank_pre_ready_i;
	input wire [(NUM_RANKS * NUM_BANKS) - 1:0] bank_act_ready_la_i;
	input wire [(NUM_RANKS * NUM_BANKS) - 1:0] bank_rdwr_ready_la_i;
	input wire [(NUM_RANKS * NUM_BANKS) - 1:0] bank_pre_ready_la_i;
	input wire [(NUM_RANKS * NUM_BANKS) - 1:0] bank_row_active_i;
	input wire [((NUM_RANKS * NUM_BANKS) * ROW_WIDTH) - 1:0] bank_open_row_i;
	input wire [NUM_RANKS - 1:0] tfaw_ok_i;
	input wire [NUM_RANKS - 1:0] trrd_ok_i;
	input wire twtr_ok_i;
	input wire trtw_ok_i;
	input wire tccd_ok_i;
	input wire [7:0] t_ccd_i;
	input wire [NUM_ENTRIES - 1:0] wr_sch_valid_i;
	input wire [(NUM_ENTRIES * BKW) - 1:0] wr_sch_bank_i;
	input wire [(NUM_ENTRIES * ROW_WIDTH) - 1:0] wr_sch_row_i;
	input wire [(NUM_ENTRIES * COL_WIDTH) - 1:0] wr_sch_col_i;
	input wire [(NUM_ENTRIES * NUM_ENTRIES) - 1:0] wr_sch_older_i;
	input wire wr_commit_ready_i;
	output wire wr_commit_valid_o;
	output wire [PTRW - 1:0] wr_commit_slot_o;
	input wire [NUM_ENTRIES - 1:0] rd_sch_valid_i;
	input wire [(NUM_ENTRIES * BKW) - 1:0] rd_sch_bank_i;
	input wire [(NUM_ENTRIES * ROW_WIDTH) - 1:0] rd_sch_row_i;
	input wire [(NUM_ENTRIES * COL_WIDTH) - 1:0] rd_sch_col_i;
	input wire [(NUM_ENTRIES * NUM_ENTRIES) - 1:0] rd_sch_older_i;
	input wire rd_issue_ready_i;
	output wire rd_issue_valid_o;
	output wire [PTRW - 1:0] rd_issue_slot_o;
	output wire evt_act_o;
	output wire evt_rd_o;
	output wire evt_wr_o;
	output wire evt_pre_o;
	output wire evt_ap_o;
	output wire [RKW - 1:0] evt_rank_o;
	output wire [BKW - 1:0] evt_bank_o;
	output wire [ROW_WIDTH - 1:0] evt_row_o;
	output wire cmd_valid_o;
	input wire cmd_ready_i;
	output wire [4:0] cmd_op_o;
	output wire [RKW - 1:0] cmd_rank_o;
	output wire [BKW - 1:0] cmd_bank_o;
	output wire [ROW_WIDTH - 1:0] cmd_row_o;
	output wire [COL_WIDTH - 1:0] cmd_col_o;
	output wire cmd_ap_o;
	output wire [31:0] stall_bp_o;
	output wire [31:0] stall_refresh_o;
	output wire [31:0] stall_turnaround_o;
	output wire [31:0] stall_tccd_o;
	output wire [31:0] stall_actlimit_o;
	output wire [31:0] stall_banktimer_o;
	output wire [31:0] stall_noreq_o;
	output wire [31:0] stall_zq_o;
	wire [0:0] w_cmd_extra;
	localparam signed [31:0] sv2v_uu_u_core_NUM_BANKS = NUM_BANKS;
	localparam signed [31:0] sv2v_uu_u_core_BKW = $clog2(sv2v_uu_u_core_NUM_BANKS);
	localparam [sv2v_uu_u_core_BKW - 1:0] sv2v_uu_u_core_ext_maint_bank_i_0 = 1'sb0;
	localparam signed [31:0] sv2v_uu_u_core_ROW_WIDTH = ROW_WIDTH;
	localparam [sv2v_uu_u_core_ROW_WIDTH - 1:0] sv2v_uu_u_core_ext_maint_row_i_0 = 1'sb0;
	localparam signed [31:0] sv2v_uu_u_core_COL_WIDTH = COL_WIDTH;
	localparam [sv2v_uu_u_core_COL_WIDTH - 1:0] sv2v_uu_u_core_ext_maint_col_i_0 = 1'sb0;
	localparam signed [31:0] sv2v_uu_u_core_MAINT_EXTRA_WIDTH = 1;
	localparam [0:0] sv2v_uu_u_core_ext_maint_extra_i_0 = 1'sb0;
	localparam signed [31:0] sv2v_uu_u_core_NUM_ENTRIES = NUM_ENTRIES;
	localparam [sv2v_uu_u_core_NUM_ENTRIES - 1:0] sv2v_uu_u_core_ext_wr_sch_pend_i_0 = 1'sb0;
	localparam [sv2v_uu_u_core_NUM_ENTRIES - 1:0] sv2v_uu_u_core_ext_rd_sch_pend_i_0 = 1'sb0;
	localparam signed [31:0] sv2v_pd_u_core_NUM_ENTRIES = NUM_ENTRIES;
	localparam [sv2v_pd_u_core_NUM_ENTRIES - 1:0] sv2v_pd_u_core_rd_sch_hit_i = 1'sb0;
	localparam [sv2v_pd_u_core_NUM_ENTRIES - 1:0] sv2v_pd_u_core_wr_sch_hit_i = 1'sb0;
	mc_cmd_arb_frfcfs #(
		.NUM_RANKS(NUM_RANKS),
		.NUM_BANKS(NUM_BANKS),
		.NUM_BG(1),
		.ROW_WIDTH(ROW_WIDTH),
		.COL_WIDTH(COL_WIDTH),
		.AXI_ID_WIDTH(IW),
		.NUM_ENTRIES(NUM_ENTRIES),
		.AGE_WIDTH(AGE_WIDTH),
		.HAS_ZQ(1'b1),
		.MAINT_EXTRA_WIDTH(1)
	) u_core(
		.rd_sch_hit_i(sv2v_pd_u_core_rd_sch_hit_i),
		.wr_sch_hit_i(sv2v_pd_u_core_wr_sch_hit_i),
		.aclk(aclk),
		.aresetn(aresetn),
		.page_policy_i(page_policy_i),
		.dual_issue_en_i(1'b0),
		.sched_order_mode_i(sched_order_mode_i),
		.sched_row_sel_i(sched_row_sel_i),
		.sched_col_sel_i(sched_col_sel_i),
		.sched_access_pref_i(sched_access_pref_i),
		.sched_wr_high_wm_i(sched_wr_high_wm_i),
		.sched_wr_batch_max_i(sched_wr_batch_max_i),
		.sched_wr_low_wm_i(sched_wr_low_wm_i),
		.sched_prio_sub_i(sched_prio_sub_i),
		.sched_qos_en_i(sched_qos_en_i),
		.rd_sch_qos_i(rd_sch_qos_i),
		.wr_sch_qos_i(wr_sch_qos_i),
		.rd_sch_age_exceed_i(rd_sch_age_exceed_i),
		.wr_sch_age_exceed_i(wr_sch_age_exceed_i),
		.rd_sch_head_rel_i(rd_sch_head_rel_i),
		.wr_sch_head_rel_i(wr_sch_head_rel_i),
		.ap_mode_en_i(ap_mode_en_i),
		.ap_close_i(ap_close_i),
		.timeout_pre_req_i(timeout_pre_req_i),
		.timeout_pre_bank_i(timeout_pre_bank_i),
		.init_done_i(init_done_i),
		.init_cmd_valid_i(init_cmd_valid_i),
		.init_cmd_op_i(init_cmd_op_i),
		.init_cmd_bank_i(init_cmd_bank_i),
		.init_cmd_row_i(init_cmd_row_i),
		.refresh_req_i(refresh_req_i),
		.refresh_drain_i(refresh_drain_i),
		.refresh_grant_o(refresh_grant_o),
		.refresh_kind_i(refresh_kind_i),
		.refresh_bank_i(refresh_bank_i),
		.t_rfc_i(t_rfc_i),
		.t_rfc_pb_i(t_rfc_pb_i),
		.zq_req_i(zq_req_i),
		.zq_grant_o(zq_grant_o),
		.t_zqcs_i(t_zqcs_i),
		.maint_req_i(1'b0),
		.maint_grant_o(),
		.maint_op_i(5'h00),
		.maint_bank_i(sv2v_uu_u_core_ext_maint_bank_i_0),
		.maint_row_i(sv2v_uu_u_core_ext_maint_row_i_0),
		.maint_col_i(sv2v_uu_u_core_ext_maint_col_i_0),
		.maint_extra_i(sv2v_uu_u_core_ext_maint_extra_i_0),
		.maint_busy_i(1'b0),
		.bank_act_ready_i(bank_act_ready_i),
		.bank_rdwr_ready_i(bank_rdwr_ready_i),
		.bank_pre_ready_i(bank_pre_ready_i),
		.bank_act_ready_la_i(bank_act_ready_la_i),
		.bank_rdwr_ready_la_i(bank_rdwr_ready_la_i),
		.bank_pre_ready_la_i(bank_pre_ready_la_i),
		.bank_row_active_i(bank_row_active_i),
		.bank_open_row_i(bank_open_row_i),
		.tfaw_ok_i(tfaw_ok_i),
		.trrd_ok_i(trrd_ok_i),
		.twtr_ok_i(twtr_ok_i),
		.trtw_ok_i(trtw_ok_i),
		.tccd_ok_i(tccd_ok_i),
		.tccd_l_ok_i(1'b1),
		.trrd_l_ok_i(1'b1),
		.pick_group_o(),
		.t_ccd_i(t_ccd_i),
		.wr_sch_valid_i(wr_sch_valid_i),
		.wr_sch_bank_i(wr_sch_bank_i),
		.wr_sch_row_i(wr_sch_row_i),
		.wr_sch_col_i(wr_sch_col_i),
		.wr_sch_older_i(wr_sch_older_i),
		.wr_sch_pend_i(sv2v_uu_u_core_ext_wr_sch_pend_i_0),
		.rd_sch_pend_i(sv2v_uu_u_core_ext_rd_sch_pend_i_0),
		.drain_close_ok_i({NUM_BANKS {1'b1}}),
		.wr_commit_ready_i(wr_commit_ready_i),
		.wr_commit_valid_o(wr_commit_valid_o),
		.wr_commit_slot_o(wr_commit_slot_o),
		.rd_sch_valid_i(rd_sch_valid_i),
		.rd_sch_bank_i(rd_sch_bank_i),
		.rd_sch_row_i(rd_sch_row_i),
		.rd_sch_col_i(rd_sch_col_i),
		.rd_sch_older_i(rd_sch_older_i),
		.rd_issue_ready_i(rd_issue_ready_i),
		.rd_issue_valid_o(rd_issue_valid_o),
		.rd_issue_slot_o(rd_issue_slot_o),
		.evt_act_o(evt_act_o),
		.evt_rd_o(evt_rd_o),
		.evt_wr_o(evt_wr_o),
		.evt_pre_o(evt_pre_o),
		.evt_ap_o(evt_ap_o),
		.evt_rank_o(evt_rank_o),
		.evt_bank_o(evt_bank_o),
		.evt_row_o(evt_row_o),
		.cmd_valid_o(cmd_valid_o),
		.cmd_timeout_pre_o(),
		.cmd_ready_i(cmd_ready_i),
		.cmd_op_o(cmd_op_o),
		.cmd_rank_o(cmd_rank_o),
		.cmd_bank_o(cmd_bank_o),
		.cmd_row_o(cmd_row_o),
		.cmd_col_o(cmd_col_o),
		.cmd_ap_o(cmd_ap_o),
		.cmd_extra_o(w_cmd_extra),
		.row2_act_o(),
		.row2_pre_o(),
		.row2_bank_o(),
		.row2_row_o(),
		.stall_bp_o(stall_bp_o),
		.stall_refresh_o(stall_refresh_o),
		.stall_turnaround_o(stall_turnaround_o),
		.stall_tccd_o(stall_tccd_o),
		.stall_actlimit_o(stall_actlimit_o),
		.stall_banktimer_o(stall_banktimer_o),
		.stall_noreq_o(stall_noreq_o),
		.stall_zq_o(stall_zq_o)
	);
	wire _unused = &{1'b0, w_cmd_extra};
endmodule

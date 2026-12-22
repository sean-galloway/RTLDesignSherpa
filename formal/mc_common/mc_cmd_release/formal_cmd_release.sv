// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// Formal harness: mc_cmd_release (memory-controllers BUG-009)
//
// The release line takes the pick's commands in fire order and hands them to
// the DFI: CMD_DELAY cycles after the push (a write's data must lead it), or
// at once while the FAST_RD_RELEASE bypass is armed. The pick spaced every
// pair of commands by the JEDEC terms IN FIRE TIME; the DRAM sees DFI time.
// The release must never let a pair reach the DFI closer than the pick fired
// it, for any term the pair carries.
//
// Two commands X then Y are tracked (free oracles pick them at their push);
// each is followed through the FIFO to the cycle it leaves for the DFI (its
// pop). For every JEDEC term s of the pair (below):
//   fire_Y - fire_X >= s   ->   pop_Y - pop_X >= s
// is asserted
//   P2  for every pair across the seam: X delayed, Y zero-delay (the only
//       place the release can compress a gap), with the DFI free to stall;
//   P3  (READY1) for every pair, with the DFI never stalling;
// and
//   P1  a delayed command never leaves before push + CMD_DELAY (a zero-delay
//       token never releases a delayed head early: the pumice BUG-033 state).
//
// The terms are the ground truth, written from JEDEC, independently of the
// spans the RTL derives; the CSRs are free (anyconst, small), so any one term
// can be the largest of its pair -- dropping a term from the RTL's span fails.
// Pairs are bank-agnostic (the release does not see banks): a term is checked
// whenever the pick could have fired the pair at that distance.
//   ACT -> ACT        tRC, tRRD, tRRD_L, tRRD_S, tFAW, tRAS + tRP_AP_RD / _WR
//   ACT -> column     tRCD            ACT -> PRE     tRAS
//   column -> column  tCCD, tCCD_L, tCCD_S;  RD -> WR tRTW;  WR -> RD tWTR
//   RD -> PRE tRTP;   RDA -> ACT tRTP + tRP_AP_RD
//   WR -> PRE tWR;    WRA -> ACT tWR + tRP_AP_WR
//   PRE -> ACT / REF  tRP
//   REF -> any        tRFC;   REFpb -> any  tRFCpb (tRFC when 0)
//   ZQCS -> any       tZQCS
// A DUAL_ISSUE word carries a lane ACT / PRE beside its column; a word is the
// set of its commands.

module formal_cmd_release #(
    parameter bit SPAN   = 1'b1,  // 1 = the span re-arm selected; 0 = the idle-run rule
    parameter bit READY1 = 1'b0,  // 1 = the DFI never stalls: P3 on every pair
    parameter bit LEGAL  = 1'b0,  // 1 = a legal CSR set (tRP_AP_* <= tRC - tRAS, tRFCpb <= tRFC)
    parameter bit RFC_DOM = 1'b0, // 1 = tRFC dominates: tRTP + tRP_AP_RD, tWR + tRP_AP_WR and tZQCS
                                  //     are each <= tRFC (true of every DDR2 / DDR3 / LPDDR2 datasheet;
                                  //     the idle-run rule's safety rests on it, the span rule's does not)
    parameter int D      = 3      // CMD_DELAY
)(
    input logic clk
);
    localparam [4:0] OP_NOP = 5'h00, OP_ACT = 5'h01, OP_RD = 5'h02, OP_RDA = 5'h03,
                     OP_WR = 5'h04, OP_WRA = 5'h05, OP_PRE = 5'h06, OP_PREA = 5'h07,
                     OP_REF = 5'h08, OP_REFPB = 5'h09, OP_MRS = 5'h0A, OP_ZQCS = 5'h0B;

    // ---- reset: one cycle low, then high ----------------------------------
    reg aresetn = 1'b0;
    always @(posedge clk) aresetn <= 1'b1;

    // ---- free inputs ------------------------------------------------------
    (* anyseq *)   logic       push_valid, cmd_ready, fast_en, pick_x, pick_y, a2, p2, hold;
    (* anyseq *)   logic [4:0] op;
    (* anyconst *) logic [2:0] c_rcd, c_rp, c_ras, c_rc, c_wr, c_rtp, c_faw, c_rrd, c_wtr, c_rtw,
                               c_ccd, c_ccd_l, c_ccd_s, c_rrd_l, c_rrd_s, c_rp_ap_rd, c_rp_ap_wr, c_rfc_pb;
    (* anyconst *) logic [3:0] c_rfc, c_zqcs;

    always @* begin
        assume (op <= OP_ZQCS);
        if (!aresetn) assume (!push_valid);
        if (READY1) assume (cmd_ready);
        if (LEGAL) begin
            assume ({1'b0, c_ras} + {1'b0, c_rp_ap_rd} <= {1'b0, c_rc});
            assume ({1'b0, c_ras} + {1'b0, c_rp_ap_wr} <= {1'b0, c_rc});
            assume ({1'b0, c_rfc_pb} <= c_rfc);
        end
        if (RFC_DOM) begin
            assume ({1'b0, c_rtp} + {1'b0, c_rp_ap_rd} <= {1'b0, c_rfc});
            assume ({1'b0, c_wr}  + {1'b0, c_rp_ap_wr} <= {1'b0, c_rfc});
            assume (c_zqcs <= c_rfc);
        end
    end

    // ---- DUT: data = {lane ACT, lane PRE, op} ------------------------------
    logic       push_ready, cmd_valid, head_valid, push_fast;
    logic [6:0] cmd_data;
    mc_cmd_release #(
        .CMD_W(7), .CMD_FIFO_DEPTH(4), .CMD_DELAY(D),
        .FAST_RD_RELEASE(1'b1), .FAST_REARM_SPAN(1'b1)
    ) dut (
        .aclk(clk), .aresetn(aresetn),
        .push_valid_i(push_valid), .push_ready_o(push_ready),
        .push_data_i({a2, p2, op}), .push_op_i(op),
        .cmd_valid_o(cmd_valid), .cmd_ready_i(cmd_ready), .cmd_data_o(cmd_data),
        .head_valid_o(head_valid),
        .head_op_i(cmd_data[4:0]), .head_act2_i(cmd_data[6]), .head_pre2_i(cmd_data[5]),
        .push_fast_o(push_fast),
        .init_done_i(1'b1), .fast_rd_en_i(fast_en), .fast_rearm_span_i(SPAN), .hold_i(hold),
        .t_rfc_i({12'd0, c_rfc}),
        .t_rcd_i({5'd0, c_rcd}), .t_rp_i({5'd0, c_rp}), .t_ras_i({5'd0, c_ras}), .t_rc_i({5'd0, c_rc}),
        .t_wr_i({5'd0, c_wr}), .t_rtp_i({5'd0, c_rtp}), .t_faw_i({5'd0, c_faw}),
        .t_rrd_i({5'd0, c_rrd}), .t_wtr_i({5'd0, c_wtr}), .t_rtw_i({5'd0, c_rtw}),
        .t_ccd_i({5'd0, c_ccd}), .t_ccd_l_i({5'd0, c_ccd_l}), .t_ccd_s_i({5'd0, c_ccd_s}),
        .t_rrd_l_i({5'd0, c_rrd_l}), .t_rrd_s_i({5'd0, c_rrd_s}),
        .t_rp_ap_rd_i({5'd0, c_rp_ap_rd}), .t_rp_ap_wr_i({5'd0, c_rp_ap_wr}), .t_rfc_pb_i({5'd0, c_rfc_pb}),
        .t_zqcs_i({12'd0, c_zqcs})
    );

    wire push = push_valid && push_ready;
    wire pop  = cmd_valid && cmd_ready;

    // ---- cycle counter and FIFO occupancy -----------------------------------
    reg [7:0] cyc = 8'd0;
    reg [3:0] occ = 4'd0;
    always @(posedge clk) begin
        cyc <= cyc + 8'd1;
        if (!aresetn) occ <= 4'd0;
        else          occ <= occ + (push ? 4'd1 : 4'd0) - (pop ? 4'd1 : 4'd0);
    end

    // ---- tracked commands X then Y ---------------------------------------
    reg       tx = 1'b0, xp = 1'b0, x_slow = 1'b0, x_a2 = 1'b0, x_p2 = 1'b0;
    reg [4:0] x_op = 5'd0;
    reg [7:0] x_fire = 8'd0, x_pop = 8'd0;
    reg [3:0] x_pos = 4'd0;
    reg       ty = 1'b0, yp = 1'b0, y_fast = 1'b0, y_a2 = 1'b0, y_p2 = 1'b0;
    reg [4:0] y_op = 5'd0;
    reg [7:0] y_fire = 8'd0;
    reg [3:0] y_pos = 4'd0;
    wire [3:0] w_ahead = occ - (pop ? 4'd1 : 4'd0);   // entries ahead of a push this cycle
    wire x_pops = tx && !xp && pop && (x_pos == 4'd0);
    wire y_pops = ty && !yp && pop && (y_pos == 4'd0);
    always @(posedge clk) if (aresetn) begin
        if (push && pick_x && !tx) begin
            tx <= 1'b1; x_op <= op; x_a2 <= a2; x_p2 <= p2; x_fire <= cyc; x_slow <= !push_fast; x_pos <= w_ahead;
        end else if (tx && !xp && pop) begin
            if (x_pos == 4'd0) begin xp <= 1'b1; x_pop <= cyc; end
            else x_pos <= x_pos - 4'd1;
        end
        if (push && pick_y && tx && !ty) begin
            ty <= 1'b1; y_op <= op; y_a2 <= a2; y_p2 <= p2; y_fire <= cyc; y_fast <= push_fast; y_pos <= w_ahead;
        end else if (ty && !yp && pop) begin
            if (y_pos == 4'd0) yp <= 1'b1;
            else y_pos <= y_pos - 4'd1;
        end
    end

    // ---- P1: a delayed command never leaves early ----------------------------
    always @(posedge clk) if (aresetn) begin
        if (x_pops && x_slow) assert (cyc - x_fire >= 8'(D));
    end

    // ---- P2 / P3: the JEDEC terms of the pair, checked at Y's pop ---------------
    function automatic [7:0] e3(input [2:0] v); e3 = {5'd0, v}; endfunction
    wire xA  = (x_op == OP_ACT) || x_a2;
    wire xR  = (x_op == OP_RD) || (x_op == OP_RDA);
    wire xRA = (x_op == OP_RDA);
    wire xW  = (x_op == OP_WR) || (x_op == OP_WRA);
    wire xWA = (x_op == OP_WRA);
    wire xP  = (x_op == OP_PRE) || (x_op == OP_PREA) || x_p2;
    wire yA  = (y_op == OP_ACT) || y_a2;
    wire yR  = (y_op == OP_RD) || (y_op == OP_RDA);
    wire yW  = (y_op == OP_WR) || (y_op == OP_WRA);
    wire yC  = yR || yW;
    wire yP  = (y_op == OP_PRE) || (y_op == OP_PREA) || y_p2;
    wire yF  = (y_op == OP_REF) || (y_op == OP_REFPB);
    wire [7:0] fgap = y_fire - x_fire;
    wire [7:0] dgap = cyc - x_pop;
    wire chk = y_pops && xp && (READY1 || (x_slow && y_fast));
    // a term s holds when the pick fired the pair at least s apart
    function automatic ok(input [7:0] s, input [7:0] f, input [7:0] d);
        ok = (f < s) || (d >= s);
    endfunction
    wire [7:0] rfc_x = (x_op == OP_REFPB && c_rfc_pb != 3'd0) ? e3(c_rfc_pb) : {4'd0, c_rfc};
    always @(posedge clk) if (aresetn && chk) begin
        if (xA && yA) begin
            a_act_rc:   assert (ok(e3(c_rc), fgap, dgap));
            a_act_rrd:  assert (ok(e3(c_rrd), fgap, dgap) && ok(e3(c_rrd_l), fgap, dgap) && ok(e3(c_rrd_s), fgap, dgap));
            a_act_faw:  assert (ok(e3(c_faw), fgap, dgap));
            a_act_ap:   assert (ok(e3(c_ras) + e3(c_rp_ap_rd), fgap, dgap) && ok(e3(c_ras) + e3(c_rp_ap_wr), fgap, dgap));
        end
        if (xA && yC) a_act_rcd: assert (ok(e3(c_rcd), fgap, dgap));
        if (xA && yP) a_act_ras: assert (ok(e3(c_ras), fgap, dgap));
        if ((xR || xW) && yC)
            a_col_ccd: assert (ok(e3(c_ccd), fgap, dgap) && ok(e3(c_ccd_l), fgap, dgap) && ok(e3(c_ccd_s), fgap, dgap));
        if (xR && yW) a_rd_rtw: assert (ok(e3(c_rtw), fgap, dgap));
        if (xW && yR) a_wr_wtr: assert (ok(e3(c_wtr), fgap, dgap));
        if (xR && yP) a_rd_rtp: assert (ok(e3(c_rtp), fgap, dgap));
        if (xRA && yA) a_rda_ap: assert (ok(e3(c_rtp) + e3(c_rp_ap_rd), fgap, dgap));
        if (xW && yP) a_wr_wr: assert (ok(e3(c_wr), fgap, dgap));
        if (xWA && yA) a_wra_ap: assert (ok(e3(c_wr) + e3(c_rp_ap_wr), fgap, dgap));
        if (xP && (yA || yF)) a_pre_rp: assert (ok(e3(c_rp), fgap, dgap));
        if ((x_op == OP_REF) || (x_op == OP_REFPB)) a_ref_rfc: assert (ok(rfc_x, fgap, dgap));
        if (x_op == OP_ZQCS) a_zq: assert (ok({4'd0, c_zqcs}, fgap, dgap));
    end

    // ---- P4: a hold is not shortened on the wire (memory-controllers ISSUE-023) ---
    // X is a mode register write whose hold rises two cycles after its push (the
    // training plane's registers) and stays up for h_len cycles counted from
    // that push; Y is pushed after it falls. With the DFI taking every command,
    // Y leaves at least h_len after X.
    reg       h_on = 1'b0, h_done = 1'b0;
    reg [7:0] h_len = 8'd0;
    always @(posedge clk) if (aresetn && tx && !ty) begin
        if (!h_done && !h_on && (cyc == x_fire + 8'd2) && hold) begin h_on <= 1'b1; h_len <= cyc - x_fire; end
        else if (h_on && hold)  h_len <= cyc - x_fire;
        else if (h_on)          begin h_on <= 1'b0; h_done <= 1'b1; end
    end
    wire h_chk = y_pops && xp && READY1 && h_done && (x_op == OP_MRS);
    always @(posedge clk) if (aresetn && h_chk) begin
        a_hold: assert (dgap >= h_len);
    end
    // c_hold needs READY1 (h_chk does), so it is reached only in span_ready1_cover;
    // the seam covers below need !READY1 and are reached only in span_cover.
    if (READY1) begin : g_cov_hold
        always @(posedge clk) if (aresetn) begin
            c_hold: cover (h_chk && x_slow && y_fast);
        end
    end

    // ---- covers: the seam is reached, and a term is exercised across it ---------
    if (!READY1) begin : g_cov_seam
    always @(posedge clk) if (aresetn) begin
        c_seam:      cover (chk && !READY1);
        c_seam_act:  cover (chk && !READY1 && xA && yA && (fgap >= e3(c_rc)) && (c_rc >= 3'd5));
        c_seam_wr:   cover (chk && !READY1 && xW && yR && (c_wtr >= 3'd5));
        c_rearm_rd:  cover (chk && !READY1 && xR && yR && (dgap <= 8'(D) + 8'd8));
    end
    end
endmodule

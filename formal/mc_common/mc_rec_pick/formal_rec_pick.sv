// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Formal harness: the record lock and the head records on records
// (memory-controllers MC-043 package 4; mc_record_store.md section 10).
// rec_pick_fw = mc_rec_rd_cam -> mc_bank_head_records RECORD -> mc_cmd_arb_bank
// REC_LOCK; free inserts (left 1..3), free DRAM-side inputs (every timer, the
// row image, refresh / maintenance / the streak break).
//
// F_EXACT (with F_FREE: free STEP / pop sequences on the CAM, the core muted;
// without: the core's own issues), every bank b,
// C_b = the CAM's live records of b NOW (its flops):
//   EXACT_HEAD  head.vld == |C_b|>=1, head.slot in C_b with no older member;
//   EXACT_BSR   head.behind_same_row == (its left > 1) OR a younger live
//               record of b on its row -- after a STEP too (section 10, the
//               head-record exactness under STEP);
//   EXACT_X     head.gated / more / more2 / gsoon == the CAM's gate, left > 1,
//               left > 2, gate-soon at the head's slot NOW (MC-043 timing
//               round 1: the core reads them from the record);
//   GATE_SAFE   no read column through a closed same-id gate (the core's
//               issues, F_NOAP task).
//   Mutant hr_step: the STEP ignored (the own-left term from the pre-edge
//   left).
// F_NOAP (the core issues): a read column whose record has left > 1 at the
//   fire never carries auto-precharge, any page policy (section 10 item 9).
//   Mutant arb_ap: the !MORE term dropped from the AP.
// F_LOCK (the core issues), in the core (spliced, rec_pick_arb_props.svh):
//   LOCK_END    the cycle a record's LAST burst fires while another pair of
//               the bus direction has a column request (none aged, no hint
//               for the pair), the next winner is not a column of the same
//               pair: the lock never chains into the pair's next record, so
//               another bank waits at most the holder's remaining run
//               (section 10 item 8, with the streak / batch cap below).
//   LOCK_BRK    a streak break (the MC-037 cap), refresh or maintenance
//               request clears the lock at the next edge.
//   Mutants arb_chain (the pick's lock from left > 1, not > 2) and
//   arb_brk (the break ignored).
`timescale 1ns / 1ps

module formal_rec_pick #(
    parameter NE = 4, parameter NB = 2, parameter RW = 2, parameter CW = 4,
    parameter IW = 2, parameter BKW = 1, parameter PTRW = 2, parameter LW = 8,
    parameter HXW = 4,
    parameter F_EXACT = 0, parameter F_NOAP = 0, parameter F_LOCK = 0,
    parameter F_FREE = 0,    // the CAM's issues free (the core muted), not the core's
    // MC-049: the head-record formation stages on (rec_pick_fw HR; tasks *_hr).
    // ISS_OH (F_NOAP): on every core fire the head records' derived issuing
    // entry (registered head / lane flags) is exactly the fired slot -- the
    // one-hot the read CAM and the issue version load from.
    //   Mutant hr_lane: the derivation ignores the lane (head flag only).
    parameter F_HR = 0
) (
    input wire aclk,
    input wire aresetn
);
    localparam FREE = F_FREE ? 1 : 0;
    (* anyseq *) reg            ins_valid, fiss_valid, iss_ready;
    (* anyseq *) reg [BKW-1:0]  ins_bank;
    (* anyseq *) reg [RW-1:0]   ins_row;
    (* anyseq *) reg [IW-1:0]   ins_id;
    (* anyseq *) reg [LW-1:0]   ins_left;
    (* anyseq *) reg [PTRW-1:0] fiss_slot;
    (* anyseq *) reg [1:0]      page_policy;
    (* anyseq *) reg            ap_mode_en, ap_conflict_only;
    (* anyseq *) reg [NB-1:0]   ap_close, drain_close_ok, ract;
    (* anyseq *) reg [NB*RW-1:0] orow;
    (* anyseq *) reg [NB-1:0]   act_rdy, rdwr_rdy, pre_rdy, act_la, rdwr_la, pre_la;
    (* anyseq *) reg            tfaw_ok, trrd_ok, twtr_ok, trtw_ok, cmd_ready;
    (* anyseq *) reg [7:0]      t_ccd, t_rcd, t_rp, t_wr, t_rtp, dir_batch_max, age_thresh;
    (* anyseq *) reg            refresh_req, refresh_drain, maint_req, brk;

    wire [NE-1:0]      valid, colok;
    wire [NE*BKW-1:0]  bank;
    wire [NE*RW-1:0]   row;
    wire [NE*NE-1:0]   older;
    wire [NE*LW-1:0]   left;
    wire [NB-1:0]      h_vld, h_bsr, h_gated, h_more, h_more2, h_gsoon;
    wire [NE-1:0]      gsoon;
    wire [NB*PTRW-1:0] h_slot;
    wire               rd_fire, cmd_valid, cmd_ap, ins_ready;
    wire [PTRW-1:0]    rd_slot;
    wire [4:0]         cmd_op;
    wire [NE-1:0]      iss_oh;

    rec_pick_fw #(.NE(NE), .NB(NB), .RW(RW), .CW(CW), .IW(IW), .FREE_ISSUE(FREE),
                  .BKW(BKW), .PTRW(PTRW), .HR(F_HR)) dut (
        .aclk(aclk), .aresetn(aresetn),
        .ins_valid_i(ins_valid), .ins_bank_i(ins_bank), .ins_row_i(ins_row), .ins_id_i(ins_id),
        .ins_left_i(ins_left), .ins_ready_o(ins_ready),
        .fiss_valid_i(fiss_valid), .fiss_slot_i(fiss_slot), .iss_ready_i(iss_ready),
        .page_policy_i(page_policy), .ap_mode_en_i(ap_mode_en), .ap_close_i(ap_close),
        .drain_close_ok_i(drain_close_ok), .ap_conflict_only_i(ap_conflict_only),
        .ract_i(ract), .orow_i(orow),
        .act_rdy_i(act_rdy), .rdwr_rdy_i(rdwr_rdy), .pre_rdy_i(pre_rdy),
        .act_la_i(act_la), .rdwr_la_i(rdwr_la), .pre_la_i(pre_la),
        .tfaw_ok_i(tfaw_ok), .trrd_ok_i(trrd_ok), .twtr_ok_i(twtr_ok), .trtw_ok_i(trtw_ok),
        .cmd_ready_i(cmd_ready), .t_ccd_i(t_ccd), .t_rcd_i(t_rcd), .t_rp_i(t_rp), .t_wr_i(t_wr),
        .t_rtp_i(t_rtp), .dir_batch_max_i(dir_batch_max), .age_thresh_i(age_thresh),
        .refresh_req_i(refresh_req), .refresh_drain_i(refresh_drain), .maint_req_i(maint_req),
        .brk_i(brk),
        .valid_o(valid), .colok_o(colok), .bank_o(bank), .row_o(row), .older_o(older),
        .left_o(left), .h_vld_o(h_vld), .h_slot_o(h_slot), .h_bsr_o(h_bsr),
        .h_gated_o(h_gated), .h_more_o(h_more), .h_more2_o(h_more2), .h_gsoon_o(h_gsoon),
        .gsoon_o(gsoon),
        .rd_fire_o(rd_fire), .rd_slot_o(rd_slot), .cmd_valid_o(cmd_valid), .cmd_op_o(cmd_op),
        .cmd_ap_o(cmd_ap), .iss_oh_o(iss_oh)
    );

    reg [7:0] f_past_valid = 0;
    always @(posedge aclk)
        f_past_valid <= f_past_valid + (f_past_valid < 8'hFF);
    initial assume (!aresetn);
    always @(posedge aclk) if (f_past_valid >= 2) assume (aresetn);

    // ENVIRONMENT: a record is 1..3 bursts (the intake never presents 0)
    always @(*) if (ins_valid) assume (ins_left >= 1 && ins_left <= 3);
    // ENVIRONMENT: the row image moves only with the device, through the
    // core's own ACT / PRE, which this harness does not model: hold it still
    // (a free image flips a record's hit with no command between, so a
    // stream's candidate could change record under it -- a world in which no
    // open row can be streamed). No aging (age_exceed is no property here; an
    // aged head that takes the pair from the lane is the age bound, by
    // design, and costs at most the one stale pick).
    always @(posedge aclk) if (f_past_valid >= 1) begin
        assume (ract == $past(ract));
        assume (orow == $past(orow));
    end
    always @(*) assume (age_thresh == 0);

    // the left of a slot
    function [LW-1:0] lft(input [PTRW-1:0] s);
        lft = left[s*LW +: LW];
    endfunction

    genvar gb;
    generate if (F_EXACT) begin : g_exact
        for (gb = 0; gb < NB; gb = gb + 1) begin : g_bank
            reg [NE-1:0] c;
            reg [3:0]    n, n_h;
            reg          younger;
            integer i;
            wire [PTRW-1:0] hs = h_slot[gb*PTRW +: PTRW];
            always @(*) begin
                n = 0; n_h = 0; younger = 1'b0;
                for (i = 0; i < NE; i = i + 1)
                    c[i] = valid[i] && (bank[i*BKW +: BKW] == gb);
                for (i = 0; i < NE; i = i + 1) begin
                    n = n + c[i];
                    if (c[i] && older[i*NE + hs]) n_h = n_h + 1;
                    if (c[i] && (i != hs) && older[hs*NE + i]
                        && (row[i*RW +: RW] == row[hs*RW +: RW])) younger = 1'b1;
                end
            end
            always @(posedge aclk) if (f_past_valid >= 4 && aresetn && $past(aresetn) && $past(aresetn, 2)) begin
                assert (h_vld[gb] == (n >= 1));                         // EXACT_HEAD
                if (h_vld[gb]) begin
                    assert (c[hs] && n_h == 0);                         // EXACT_HEAD
                    assert (h_bsr[gb] == ((lft(hs) > 1) || younger));   // EXACT_BSR
                    // EXACT_X (MC-043 timing round 1): the record's own facts,
                    // which the core reads instead of the CAM by slot
                    assert (h_gated[gb] == !colok[hs]);
                    assert (h_more[gb]  == (lft(hs) > 1));
                    assert (h_more2[gb] == (lft(hs) > 2));
                    // the CAM's gate-soon reaches the record; the record's
                    // gsoon also carries the early-request hint (same-id
                    // chains), only ever on a gated record
                    // (bursts-ahead form: the record's gsoon is the CAM's
                    // early request ANDed with the row-hit guard)
                    if (h_gsoon[gb]) assert (gsoon[hs] && !colok[hs]);
                end
            end
            always @(posedge aclk) if (f_past_valid >= 3 && aresetn) begin
                cover (h_vld[gb] && lft(hs) == 2 && younger);
                cover (h_vld[gb] && $past(rd_fire) && $past(lft(rd_slot)) == 3 && hs == $past(rd_slot));
            end
        end
    end endgenerate

    generate if (F_NOAP) begin : g_noap
        always @(posedge aclk) if (f_past_valid >= 3 && aresetn) begin
            if (rd_fire && cmd_valid && (lft(rd_slot) > 1)) assert (!cmd_ap);
            if (rd_fire) assert (colok[rd_slot]);                         // GATE_SAFE
            if (F_HR && rd_fire) assert (iss_oh == (NE'(1) << rd_slot));  // ISS_OH (MC-049)
            if (F_HR) cover (rd_fire && (rd_slot != h_slot[(bank[rd_slot*BKW +: BKW])*PTRW +: PTRW]));
            cover (rd_fire && cmd_valid && cmd_ap && lft(rd_slot) == 1);
            // MC-043 fix round (round 11 cause 2): a record gated last cycle
            // fires right after its predecessor's last burst (the gate-soon
            // hand-off at tCCD 1); GATE_SAFE above holds it to an open gate
            cover (rd_fire && $past(rd_fire) && ($past(lft(rd_slot)) == 1)
                   && !(($past(colok) >> rd_slot) & 1'b1));
            cover (rd_fire && cmd_valid && lft(rd_slot) == 2 && ap_mode_en && ap_close != 0);
        end
    end endgenerate

    // F_LOCK: the properties live in the core (rec_pick_arb_props.svh, spliced)
endmodule

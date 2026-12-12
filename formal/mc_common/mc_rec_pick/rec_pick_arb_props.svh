    // ---- formal: the record lock (spliced by formal/mc_common/mc_rec_pick;
    //      memory-controllers MC-043 package 4). Not part of the RTL. ----
`ifdef FORMAL
    reg [3:0]         f_lk_pv = 4'd0;
    reg               f_lk_end_q, f_lk_brk_q;
    reg [NPAIR-1:0]   f_lk_lu_q;     // last cycle's head / lane choice per pair
    reg [PAIRW-1:0]   f_lk_pair_q;
    always @(posedge aclk) begin
        if (f_lk_pv != 4'hF) f_lk_pv <= f_lk_pv + 4'd1;
        // LOCK_END antecedent: the record's last burst fires now, another
        // pair of the bus direction has a column request, nothing aged, and
        // no hint is pending for the pair (a hint is the pair's own next op)
        f_lk_lu_q   <= w_cand_lu;
        // (MC-043 fix round: no exclusion for a candidate that moved between
        // head and lane under the lock any more -- the core drops the pick
        // that would chain after such a switch, w_lk_mis)
        f_lk_end_q  <= aresetn && REC_LOCK && w_col_fire_now && !w_cmore[w_win_pair]
                    && (f_lk_pv >= 4'd2)
                    && (w_win_pair[0] == r_dir)
                    && |(w_req_col_dir & ~(NPAIR'(1) << w_win_pair))
                    && (r_aged == '0) && !(r_hint_vld && (r_hint_pair == w_win_pair));
        f_lk_pair_q <= w_win_pair;
        f_lk_brk_q  <= aresetn && REC_LOCK && (rec_lock_brk_i || refresh_req_i || maint_req_i);
    end
    // LOCK_PAST (MC-043 fix round): after a record's last burst fires, its
    // pair is not locked next cycle -- the lock never runs past its record
    // (whatever the pair's candidate became). Mutant arb_chain.
    // LOCK_EXACT: a locked winner fires a record's LAST burst only when the
    // pair's candidate changed record since last cycle (the switch the core
    // then absorbs, w_lk_mis): the lock decided a cycle ahead is exact for
    // its record. Mutant arb_chain (now absorbed by w_lk_mis at LOCK_END).
    logic [NPAIR-1:0][MC_HEAD_SLOT_W-1:0] f_cslot_q;
    always @(posedge aclk)
        for (int p = 0; p < NPAIR; p++) f_cslot_q[p] <= w_cand[p].slot;
    always @(posedge aclk) if (aresetn && REC_LOCK && (f_lk_pv >= 4'd3)) begin
        if (r_win_vld && r_win_lock && w_col_fire_now && !w_cmore[w_win_pair])
            assert (w_cand[w_win_pair].slot != f_cslot_q[w_win_pair]);
    end
    reg f_lk_last_q;
    always @(posedge aclk)
        f_lk_last_q <= aresetn && REC_LOCK && w_col_fire_now && !w_cmore[w_win_pair] && (f_lk_pv >= 4'd2);
    always @(posedge aclk) if (aresetn && (f_lk_pv >= 4'd3)) begin
        if (f_lk_end_q) assert (!(r_win_vld && (r_win_cls == CL_COL) && (r_win_pair == f_lk_pair_q)));
        if (f_lk_last_q) assert (!(r_win_vld && r_win_lock && (r_win_pair == f_lk_pair_q)));
        if (f_lk_brk_q) assert (!r_win_lock);
        // the switch the old exclusion covered: a locked winner fires a
        // record's last burst (its candidate moved under the lock)
        cover (r_win_vld && r_win_lock && w_col_fire_now && !w_cmore[w_win_pair]);
        cover (f_lk_end_q);
        cover (r_win_vld && r_win_lock && w_col_fire_now);
    end
    // LANE_VISIBLE (MC-043 fix round, review finding 2): a read pair whose
    // head record is a gated row hit, with an ungated row hit in the bank's
    // row-hit lane and the bank's column timer within the pipe, requests a
    // column the next cycle (the lane is not hidden behind the gated head).
    // Mutant arb_lane: the gated-head bypass dropped.
    reg [NPAIR-1:0] f_lane_q;
    always @(posedge aclk) begin
        for (int p = 0; p < NPAIR; p = p + 2) begin
            automatic int pb = p >> 1;
            f_lane_q[p] <= aresetn && REC_LOCK && LU_ROW_HIT && !r_shadow[p]
                        && w_rec1[p].vld && w_rec1[p].hit && w_rec1[p].gated && !w_rec1[p].age_exceed
                        && w_rech[p].vld && w_rech[p].hit
                        && rd_slot_x_i[PTRW'(w_rech[p].slot)][MC_HX_COLOK]
                        && bank_rdwr_ready_la_i[RK0][pb]
                        && !w_ref_dmd_block[pb] && !w_rfc_dmd_block[pb];
            f_lane_q[p+1] <= 1'b0;
        end
    end
    always @(posedge aclk) if (aresetn && (f_lk_pv >= 4'd3)) begin
        for (int p = 0; p < NPAIR; p = p + 2) begin
            if (f_lane_q[p]) assert (r_req[p] && r_is_col[p]);
        end
        cover (|f_lane_q);
    end
    // TICKET (MC-043 package 5): a read column fires only into return-ring
    // room. The ticket is taken at issue, so a read on the DRAM without one
    // has no slot for its data (the pumice record-plane bug: the sink was
    // checked at the request stage only, and a held / speculated winner
    // fired after the ring filled). Mutant: drop the fire-stage re-check.
    always @(posedge aclk) if (aresetn && REC_LOCK) begin
        assert (!rd_issue_valid_o || rd_issue_ready_i);
        cover (r_win_vld && (r_win_cls == CL_COL) && !r_win_pair[0] && !rd_issue_ready_i);
    end
    // NO_SPEC_PRE (MC-043 row bucket, the no-speculation ruling): under the
    // record lock the winner register never loads a PRE speculated from a
    // column (the last COL -> PRE short hop); a demand PRE comes from the
    // decode's own request and may ride the row lane. Mutant: drop the
    // REC_LOCK term from the speculation. The cover keeps the antecedent the
    // ruling removed reachable in spirit: a demand PRE does fire.
    always @(posedge aclk) if (aresetn && REC_LOCK) begin
        assert (!(w_spec_vld && (w_spec_cls == CL_PRE)));
        // NO_SPEC_ACT / NO_SPEC_ACT_COL: nor an ACT speculated from a PRE, nor
        // a column speculated from an ACT (mutants: drop the REC_LOCK term)
        assert (!(w_spec_vld && (w_spec_cls == CL_ACT)));
        assert (!(w_spec_vld && (w_spec_cls == CL_COL) && (w_win_cls == CL_ACT)));
        cover (w_dmd_fire && (w_win_cls == CL_PRE));
    end
    // DRN_ONCE (MC-043 refresh drain): within one REFab episode the
    // registered override never targets a bank an earlier override PRE of
    // the same episode already closed -- the drain issues one PRE per open
    // bank, no re-picks on the lagging row image. Mutant: drop the
    // exclusion (w_drn_excl = '0). The cover: an episode drains two banks.
    reg [NUM_BANKS-1:0] f_dm;
    wire f_drn_ep = init_done_i && (refresh_req_i || refresh_drain_i);
    always @(posedge aclk)
        if (!aresetn || !f_drn_ep) f_dm <= '0;
        else if (w_fire && w_ovr_reg && (w_ovr_op == OP_PRE)) f_dm <= f_dm | (NUM_BANKS'(1) << w_ovr_bank);
    always @(posedge aclk) if (aresetn && REC_LOCK && f_drn_ep && (f_drn_ep)) begin
        if (w_ovr_reg && (w_ovr_op == OP_PRE)) assert (!f_dm[w_ovr_bank]);
        cover (w_fire && w_ovr_reg && (w_ovr_op == OP_PRE) && (f_dm != '0));
    end
`endif

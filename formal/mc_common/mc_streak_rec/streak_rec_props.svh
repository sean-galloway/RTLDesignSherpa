    // ---- formal: the streak batch on the record store (spliced by
    //      formal/mc_common/mc_streak_rec; memory-controllers MC-043 fix
    //      round, review finding 1). Not part of the RTL. ----
`ifdef FORMAL
    reg [3:0] f_pv = 4'd0;
    always @(posedge aclk) if (f_pv != 4'hF) f_pv <= f_pv + 4'd1;
    initial assume (!aresetn);
    always @(posedge aclk) if (f_pv >= 4'd1) assume (aresetn);
    // ENVIRONMENT (mc_rec_rd_cam): a live record's same-id gate only opens
    // (r_sid clears on its predecessor's retirement, never sets); a slot is
    // empty for at least a cycle between two records (a popping slot is
    // still live in its pop cycle, so it is never the insert's free slot).
    // fair_cap small so a trigger forms inside the depth.
    always @(posedge aclk) if (f_pv >= 4'd1) begin
        for (int e = 0; e < NUM_ENTRIES; e++) begin
            if ($past(rd_sch_valid_i[e]) && rd_sch_valid_i[e] && $past(rd_slot_x_i[e][MC_HX_COLOK]))
                assume (rd_slot_x_i[e][MC_HX_COLOK]);
        end
    end
    always @(*) assume (fair_en_i && (fair_cap_i >= 8'd1) && (fair_cap_i <= 8'd2));
    // BATCH_COLOK: every live read batch member is a column candidate. A
    // gated read in the batch cannot issue until the older record of its id
    // retires, which (on the streaming row, outside the batch) is blocked:
    // the batch then ends only on FAIR_ESCAPE. Mutant: drop the COLOK term
    // from w_oth_rd.
    always @(posedge aclk) if (aresetn && (f_pv >= 4'd2)) begin
        for (int e = 0; e < NUM_ENTRIES; e++)
            assert (!(g_streak_cap.r_act && g_streak_cap.r_bat_rd[e] && rd_sch_valid_i[e]
                      && !rd_slot_x_i[e][MC_HX_COLOK]));
        // the case the rule is about: a batch forms while a gated read of
        // another id waits off the streaming row
        cover (g_streak_cap.w_trig && |(rd_sch_valid_i & ~{rd_slot_x_i[3][MC_HX_COLOK],
                rd_slot_x_i[2][MC_HX_COLOK], rd_slot_x_i[1][MC_HX_COLOK], rd_slot_x_i[0][MC_HX_COLOK]}));
        cover (g_streak_cap.r_act && |g_streak_cap.r_bat_rd);
    end
`endif

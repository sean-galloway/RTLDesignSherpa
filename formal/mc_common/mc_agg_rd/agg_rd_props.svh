// agg_rd_props.svh -- spliced into
// projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_agg_rd.sv before
// endmodule by this directory's Makefile (FLAT_SPLICE). The RTL carries no
// assertions; spliced, the properties see the block's internal nets.
// memory-controllers MC-044, common-ip/docs/mc_agg_cam.md section 9.1:
//   a_id    (1)  a member joins only an entry of its own id
//   a_ba    (2)  ... and of its own burst
//   a_cons  (3)  host ARs = members emitted downstream + members held
//   a_order (5)  same-id entries leave oldest first; a pass-through never
//                passes an open entry of its id; a member joins only the
//                youngest open entry of its id (a_join_young)
//   a_age   (6)  an entry past its age, with no older same-id entry, is
//                offered (some entry leaves)
//   a_mask  (8)  an emitted AR's member mask: one bit per member, the top
//                one at its last beat, none before its first
//   a_off   (9)  AGG.enable = 0: no entry is allocated or joined
//   a_idle  (11) idle K cycles: an entry with no older same-id entry is
//                offered
//   a_live  (10) downstream always ready: no entry outlives its age plus
//                the entries ahead of it
// (4 and 7 are the write side's.) Mutants: see this directory's notes.
`ifdef FORMAL
    localparam int F_N = NUM_ENTRIES;
    // shadow age matrix and wait counters, from the handshakes
    logic [F_N-1:0] f_older [F_N];      // [i][j]: i allocated before j
    logic [7:0]     f_cnt   [F_N];
    logic [7:0]     f_up, f_dn;
    logic [3:0]     f_quiet;
    logic [F_N-1:0] f_osame;            // an older open entry has my id
    always_comb
        for (int k = 0; k < F_N; k++) begin
            f_osame[k] = 1'b0;
            for (int j = 0; j < F_N; j++)
                if (j != k && w_open[j] && f_older[j][k]
                    && (w_id[j*IW +: IW] == w_id[k*IW +: IW])) f_osame[k] = 1'b1;
        end
    logic [7:0] f_held, f_dn_add;
    always_comb begin
        f_held = '0;
        for (int k = 0; k < F_N; k++)
            if (w_open[k]) f_held = f_held + 8'(w_nmem[k*MW +: MW]);
        f_dn_add = '0;
        for (int b = 0; b < BEATS; b++) f_dn_add = f_dn_add + 8'(m_ar_mlast_o[b]);
        if (f_dn_add == '0) f_dn_add = 8'd1;
    end
    always @(posedge aclk) begin
        if (!aresetn) begin
            for (int i = 0; i < F_N; i++) begin f_older[i] <= '0; f_cnt[i] <= '0; end
            f_up <= '0; f_dn <= '0; f_quiet <= '0;
        end else begin
            if (s_axi_arvalid && s_axi_arready) f_up <= f_up + 8'd1;
            if (m_axi_arvalid && m_axi_arready) f_dn <= f_dn + f_dn_add;
            f_quiet <= s_axi_arvalid ? 4'd0 : ((f_quiet == 4'hF) ? f_quiet : f_quiet + 4'd1);
            for (int k = 0; k < F_N; k++)
                if (w_open[k] && f_cnt[k] != 8'hFF) f_cnt[k] <= f_cnt[k] + 8'd1;
            if (w_do_alloc) begin
                f_cnt[w_free_slot] <= '0;
                for (int j = 0; j < F_N; j++) begin
                    f_older[w_free_slot][j] <= 1'b0;
                    if (j != int'(w_free_slot)) f_older[j][w_free_slot] <= w_open[j];
                end
            end
        end
    end

    always @(posedge aclk) if (aresetn) begin
        if (w_do_merge) begin
            a_id: assert (w_id[int'(w_hit_slot)*IW +: IW] == s_axi_arid);
            a_ba: assert (w_ba[int'(w_hit_slot)*BAW +: BAW] == s_axi_araddr[AW-1:BBO]);
            // (5) a member joins only the YOUNGEST open entry of its id, so
            // it never rides out ahead of a same-id transaction it followed
            for (int j = 0; j < F_N; j++)
                if (j != int'(w_hit_slot) && w_open[j] && (w_id[j*IW +: IW] == s_axi_arid))
                    a_join_young: assert (!f_older[w_hit_slot][j]);
        end
        a_cons: assert (f_up == f_dn + f_held);
        if (w_ev_take) begin
            a_order: assert (!f_osame[w_off_slot]);
            a_mask_n: assert ($countones(r_mlast[w_off_slot]) == int'(w_nmem[int'(w_off_slot)*MW +: MW]));
            a_mask_top: assert (r_mlast[w_off_slot][w_nb[int'(w_off_slot)*(BW+1) +: BW] - 1'b1]);
            a_mask_lo: assert ((r_mlast[w_off_slot] & ((BEATS'(1) << r_sb0[w_off_slot]) - 1'b1)) == '0);
        end
        if (m_axi_arvalid && m_axi_arready && !w_off_ev)
            for (int k = 0; k < F_N; k++)
                a_pt_order: assert (!(w_open[k] && w_id[k*IW +: IW] == s_axi_arid));
        if (!cfg_enable_i) a_off: assert (!w_do_alloc && !w_do_merge);
        // the idle exit is exact: it fires exactly after K request-free cycles
        a_idle_exact: assert (w_idle == ((cfg_idle_i != '0) && (f_quiet >= cfg_idle_i)));
        for (int k = 0; k < F_N; k++) begin
            if (w_open[k] && !f_osame[k] && (f_cnt[k] > 8'(cfg_age_i)))
                a_age: assert (w_ev_valid);
            if (w_open[k] && !f_osame[k] && (cfg_idle_i != '0) && (f_quiet >= cfg_idle_i))
                a_idle: assert (w_ev_valid);
        end
    end
    // (10) liveness, bounded: while downstream ready has never dropped, no
    // entry stays open longer than its age plus the entries ahead of it
    logic f_allrdy;
    always @(posedge aclk)
        if (!aresetn) f_allrdy <= 1'b1;
        else if (!m_axi_arready) f_allrdy <= 1'b0;
    always @(posedge aclk) if (aresetn && f_allrdy)
        for (int k = 0; k < F_N; k++)
            if (w_open[k]) a_live: assert (f_cnt[k] <= 8'(cfg_age_i) + 8'(2 * F_N + 2));
`endif

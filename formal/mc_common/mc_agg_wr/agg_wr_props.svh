// agg_wr_props.svh -- spliced into
// projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_agg_wr.sv before
// endmodule by this directory's Makefile (FLAT_SPLICE). The RTL carries no
// assertions; spliced, the properties see the block's internal nets.
// memory-controllers MC-044, common-ip/docs/mc_agg_cam.md section 9.1:
//   a_id / a_ba (1, 2)   a member joins only an entry of its own id and burst
//   a_join_young (5)     ... and only the youngest open entry of its id
//   a_cons  (3)          host AWs = members sent downstream + members held
//   a_wdata (4)          a drained beat carries, per byte, the LAST member's
//                        byte with that strobe, and the OR of the strobes
//   a_order (5)          same-id entries leave oldest first; a pass-through
//                        never passes an open entry of its id
//   a_age   (6)          an eligible-by-W entry past its age, with no older
//                        same-id entry, is offered
//   a_b     (7)          host Bs = downstream Bs each counted (members) times
//   a_off   (9)          AGG.enable = 0: no entry is allocated or joined
//   a_live  (10)         downstream AW ready always: no entry outlives its
//                        age plus its W and the entries ahead of it
//   a_idle / a_idle_exact (11)  the idle exit is exact and makes entries
//                        eligible
`ifdef FORMAL
    localparam int F_N = NUM_ENTRIES;
    logic [F_N-1:0] f_older [F_N];
    logic [7:0]     f_cnt   [F_N];
    logic [7:0]     f_up, f_dn, f_upb, f_dnb;
    logic [3:0]     f_quiet;
    logic [F_N-1:0] f_osame;
    // shadow of each slot's bytes: value and valid, later member wins
    logic [7:0]     f_byte [F_N][BEATS][SW];
    logic           f_bv   [F_N][BEATS][SW];
    always_comb
        for (int k = 0; k < F_N; k++) begin
            f_osame[k] = 1'b0;
            for (int j = 0; j < F_N; j++)
                if (j != k && w_open[j] && f_older[j][k]
                    && (w_id[j*IW +: IW] == w_id[k*IW +: IW])) f_osame[k] = 1'b1;
        end
    logic [7:0] f_held;
    always_comb begin
        f_held = '0;
        for (int k = 0; k < F_N; k++)
            if (w_open[k]) f_held = f_held + 8'(w_nmem[k*MW +: MW]);
    end
    always @(posedge aclk) begin
        if (!aresetn) begin
            for (int i = 0; i < F_N; i++) begin f_older[i] <= '0; f_cnt[i] <= '0; end
            f_up <= '0; f_dn <= '0; f_upb <= '0; f_dnb <= '0; f_quiet <= '0;
        end else begin
            if (s_axi_awvalid && s_axi_awready) f_up  <= f_up + 8'd1;
            if (w_bq_push)                     f_dn  <= f_dn + 8'(w_bq_in) + 8'd1;
            if (s_axi_bvalid && s_axi_bready)  f_upb <= f_upb + 8'd1;
            if (w_bq_pop)                      f_dnb <= f_dnb + 8'(w_bq_head) + 8'd1;
            f_quiet <= s_axi_awvalid ? 4'd0 : ((f_quiet == 4'hF) ? f_quiet : f_quiet + 4'd1);
            for (int k = 0; k < F_N; k++)
                if (w_open[k] && f_cnt[k] != 8'hFF) f_cnt[k] <= f_cnt[k] + 8'd1;
            if (w_do_alloc) begin
                f_cnt[w_free_slot] <= '0;
                for (int b = 0; b < BEATS; b++)
                    for (int y = 0; y < SW; y++) f_bv[w_free_slot][b][y] <= 1'b0;
                for (int j = 0; j < F_N; j++) begin
                    f_older[w_free_slot][j] <= 1'b0;
                    if (j != int'(w_free_slot)) f_older[j][w_free_slot] <= w_open[j];
                end
            end
            if (w_absorb)
                for (int y = 0; y < SW; y++)
                    if (s_axi_wstrb[y]) begin
                        f_byte[w_wd_slot][w_abs_beat][y] <= s_axi_wdata[8*y +: 8];
                        f_bv  [w_wd_slot][w_abs_beat][y] <= 1'b1;
                    end
        end
    end

    always @(posedge aclk) if (aresetn) begin
        if (w_do_merge) begin
            a_id: assert (w_id[int'(w_hit_slot)*IW +: IW] == s_axi_awid);
            a_ba: assert (w_ba[int'(w_hit_slot)*BAW +: BAW] == s_axi_awaddr[AW-1:BBO]);
            for (int j = 0; j < F_N; j++)
                if (j != int'(w_hit_slot) && w_open[j] && (w_id[j*IW +: IW] == s_axi_awid))
                    a_join_young: assert (!f_older[w_hit_slot][j]);
        end
        a_cons: assert (f_up == f_dn + f_held);
        a_b:    assert (f_upb == f_dnb + 8'(r_bcnt) || (w_bq_valid && f_upb == f_dnb + 8'(r_bcnt)));
        a_b_rpt: assert (!w_bq_valid || (r_bcnt <= w_bq_head));
        if (w_drain && m_axi_wvalid)
            for (int y = 0; y < SW; y++) begin
                a_wstrb: assert (m_axi_wstrb[y] == f_bv[w_ds_slot][w_dr_beat][y]);
                if (m_axi_wstrb[y])
                    a_wdata: assert (m_axi_wdata[8*y +: 8] == f_byte[w_ds_slot][w_dr_beat][y]);
            end
        if (w_ev_take) a_order: assert (!f_osame[w_off_slot]);
        if (m_axi_awvalid && m_axi_awready && !w_off_ev)
            for (int k = 0; k < F_N; k++)
                a_pt_order: assert (!(w_open[k] && w_id[k*IW +: IW] == s_axi_awid));
        if (!cfg_enable_i) a_off: assert (!w_do_alloc && !w_do_merge);
        a_idle_exact: assert (w_idle == ((cfg_idle_i != '0) && (f_quiet >= cfg_idle_i)));
        for (int k = 0; k < F_N; k++) begin
            if (w_open[k] && w_elig[k] && !f_osame[k] && (f_cnt[k] > 8'(cfg_age_i)))
                a_age: assert (w_ev_valid);
            if (w_open[k] && w_elig[k] && !f_osame[k] && (cfg_idle_i != '0) && (f_quiet >= cfg_idle_i))
                a_idle: assert (w_ev_valid);
        end
    end
    // (10) liveness, bounded: downstream AW ready never dropped, and every
    // member's W landed: no entry outlives its age plus the entries ahead
    logic f_allrdy;
    always @(posedge aclk)
        if (!aresetn) f_allrdy <= 1'b1;
        else if (!m_axi_awready || !w_ds_room || !w_bq_room) f_allrdy <= 1'b0;
    logic [7:0] f_wcnt [F_N];           // cycles since the slot's W all landed
    always @(posedge aclk)
        for (int k = 0; k < F_N; k++)
            if (!aresetn || !w_open[k] || !w_elig[k]) f_wcnt[k] <= '0;
            else if (f_wcnt[k] != 8'hFF) f_wcnt[k] <= f_wcnt[k] + 8'd1;
    always @(posedge aclk) if (aresetn && f_allrdy)
        for (int k = 0; k < F_N; k++)
            if (w_open[k] && w_elig[k])
                a_live: assert (f_wcnt[k] <= 8'(cfg_age_i) + 8'(2 * F_N + 2));
    always @(posedge aclk) if (aresetn)
        c_merge2: cover (w_ev_take && (w_nmem[int'(w_off_slot)*MW +: MW] == MW'(2)));
`endif

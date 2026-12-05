// onyx_monlite_ts_props.svh -- spliced before endmodule of onyx_monlite by
// formal/onyx/onyx_monlite_ts/Makefile. Not an include file for the RTL: the
// RTL carries no assertions.
//
// The event stamp. Each class-queue entry carries only the low TS_LO_W bits
// of its event cycle's i_mon_time, and the full 64-bit stamp is rebuilt when
// the head is picked; a head that reaches age 2 ** TS_LO_W - 1 untaken is
// dropped and counted (w_age_out). This file checks the stamp end to end
// against a shadow of the class queues that keeps every event's full time:
//
//   ap_ts_exact     a class packet written to the output queue carries the
//                   i_mon_time of the cycle its tap fired (the input stage
//                   registers the tap; LOCK_WAIT's event is the release)
//   ap_vld_shadow   the shadow and the class queue agree on empty
//   ap_no_age_ready with monbus_ready high every cycle since reset, no head
//                   ever ages out (the drain bound TS_LO_W is sized from);
//                   checked only at the RTL's own TS_LO_W
//
// Two flats use this file. formal/onyx/onyx_monlite_ts keeps the RTL's
// TS_LO_W (5 at the .sby's HOLD_DEPTH 2: an age-out at 31 cycles, beyond any
// tractable BMC depth here), so it checks the stamp path, the wrap and
// same-cycle lock-wait releases at shallow depth, plus ap_no_age_ready.
// formal/onyx/onyx_monlite_ts_l3 rewrites TS_LO_W to 3 in its prep copy
// (FLAT_PREP; the RTL is untouched): the low bits wrap every 8 cycles and a
// head ages out at 7, so the aliasing the age-out exists to prevent is
// reachable, and ap_ts_exact holds through it. The stamp logic is written
// for any TS_LO_W.
//
// Environment: reset at step 0, then held off; i_mon_time advances by exactly
// one a cycle (a cycle counter, as both rigs drive it; the RTL requires it:
// with a stalled time two entries of a class could share a stamp, and the
// second could pass the last representable age); the gather slots are below
// SLOTS. To keep the BMC tractable the admission layers are open and the
// window off (their logic is proved in formal/onyx/onyx_monlite and
// simulated in the pair rig), and only TXN_START, MEM_READ and LOCK_WAIT
// fire (LOCK_WAIT x N_REQ classes, several releasing in one cycle). Every
// class's stamp is the same RTL (r_ev_time_lo into the queue's upper field,
// w_hd_wrapped, w_out_ts); the rig's three FULL cells check all eleven
// classes' stamps in simulation. monbus_ready is free.

`ifdef FORMAL
    logic f_init = 1'b1;
    always_ff @(posedge clk) f_init <= 1'b0;
    logic [63:0] f_time_q;
    always_ff @(posedge clk) f_time_q <= i_mon_time;
    always_comb begin
        am_reset: assume (f_init ? !rst_n : rst_n);
        am_time:  assume (f_init || (i_mon_time == f_time_q + 64'd1));
        for (int p = 0; p < N_PORTS; p++)
            am_gather_slot: assume (32'(r_ev_gather_slot[p]) < SLOTS);
        am_classes: assume ((evt_gather_i == '0) && (evt_read_wasted_i == '0)
                            && !evt_absorb_i && !evt_wb_i);
        am_layers:  assume (cfg_mon_enable && cfg_perf_enable && cfg_error_enable
                            && (cfg_pkt_mask == '0) && (cfg_perf_mask == '0)
                            && (cfg_error_mask == '0) && (cfg_port_mask == '0)
                            && !cfg_addr_win_enable);
    end

    // every class's event time: its tap fired the cycle before it was
    // admitted
    logic [63:0] f_ev_time [N_CL];
    always_comb begin
        for (int c = 0; c < N_CL; c++) f_ev_time[c] = f_time_q;
    end

    // the shadow class queues: full times, pushed and popped with the RTL's
    // own accept / take / age-out
    localparam int FAW = $clog2(HOLD_DEPTH);
    logic [63:0]  f_q   [N_CL][HOLD_DEPTH];
    logic [FAW:0] f_cnt [N_CL];
    logic [FAW-1:0] f_rp [N_CL];
    logic [FAW-1:0] f_wp [N_CL];
    logic [N_CL-1:0] f_push, f_pop;
    always_comb begin
        for (int c = 0; c < N_CL; c++) begin
            f_push[c] = c_fire[c] && w_hd_wr_rdy[c];
            f_pop[c]  = w_hd_vld[c] && ((w_take && (w_pick == CL_W'(c))) || w_age_out[c]);
        end
    end
    always_ff @(posedge clk) begin
        if (!rst_n) begin
            for (int c = 0; c < N_CL; c++) begin
                f_cnt[c] <= '0;
                f_rp[c]  <= '0;
                f_wp[c]  <= '0;
            end
        end else begin
            for (int c = 0; c < N_CL; c++) begin
                if (f_push[c]) begin
                    f_q[c][f_wp[c]] <= f_ev_time[c];
                    f_wp[c] <= f_wp[c] + FAW'(1);
                end
                if (f_pop[c]) f_rp[c] <= f_rp[c] + FAW'(1);
                f_cnt[c] <= f_cnt[c] + (FAW+1)'(f_push[c]) - (FAW+1)'(f_pop[c]);
            end
        end
    end

    // monbus_ready high in every cycle since reset
    logic f_rdy_always = 1'b1;
    always_ff @(posedge clk) begin
        if (!rst_n)            f_rdy_always <= 1'b1;
        else if (!monbus_ready) f_rdy_always <= 1'b0;
    end

    localparam bit F_AUTO_TS = (TS_LO_W == $clog2(TS_AGE_BOUND + 2));
    logic f_live = 1'b0;
    always_ff @(posedge clk) f_live <= !f_init;
    wire f_chk = f_live && rst_n;
    always_comb begin
        if (f_chk) begin
            for (int c = 0; c < N_CL; c++)
                ap_vld_shadow: assert (w_hd_vld[c] == (f_cnt[c] != '0));
            if (w_take)
                ap_ts_exact: assert (fifo_wdata[QW-1:MONBUS_PKT_WIDTH] == f_q[w_pick][f_rp[w_pick]]);
            // only at the RTL's own sizing (formal/onyx/onyx_monlite_ts_l3
            // forces TS_LO_W below the drain bound to reach the age-out)
            if (F_AUTO_TS && f_rdy_always && monbus_ready)
                ap_no_age_ready: assert (w_age_out == '0);
            // non-vacuity: a head aged out under backpressure, a take of a
            // head whose low bits wrapped, and two requesters' lock-wait
            // releases admitted in one cycle
            cp_age_out:    cover (|w_age_out);
            cp_wrap_take:  cover (w_take && w_hd_wrapped[w_pick]);
            cp_lw_pair:    cover (f_push[CL_LW] && f_push[CL_LW + 1]);
        end
    end
`endif

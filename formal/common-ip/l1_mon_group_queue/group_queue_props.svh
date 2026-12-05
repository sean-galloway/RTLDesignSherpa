// group_queue_props.svh -- spliced before endmodule of l1_mon_group_queue
// by formal/common-ip/l1_mon_group_queue/Makefile. Not an include file for
// the RTL: the RTL carries no assertions.
//
// The engine's contract (jet-prime delta 07), from reset, at the formal
// configuration the .sby sets (N_CAND=3, EV_W 8/4/8, DEPTH=2):
//
//   ap_tagged      one event, chosen freely (class f_cls fired in cycle
//                  f_tc), leaves as the f_need-th event packet, where
//                  f_need = events accepted before its cycle + co-firing
//                  classes of lower index; the packet carries its class's
//                  type and code (EV_PTYPE / EV_CODE, distinct per class in
//                  the .sby), its own payload (zero-extended) and the
//                  cycle's timestamp. Order, payload layout and timestamps
//                  in one.
//   ap_no_invent   never more event packets out than events accepted
//   ap_drained     a drained engine has emitted every event it accepted
//   ap_loss_full   events are lost only while the queue is full, and
//                  then all of the cycle's events
//   ap_out_hold    the output holds while valid and not taken
//
// Environment: a reset first; the parent's payloads are zero above the
// class width; i_mon_time counts cycles; the drop report is pushed only with no
// class firing into a drained engine (the parent's rule).

`ifdef FORMAL
    logic        f_past = 1'b0;
    logic [7:0]  f_t    = 8'd0;
    logic [7:0]  f_in   = 8'd0;   // events accepted
    logic [7:0]  f_out  = 8'd0;   // event packets emitted
    logic [7:0]  f_occ  = 8'd0;   // entries in the queue (writes - pops)
    logic        f_armed = 1'b0;
    logic [7:0]  f_need  = 8'd0;
    logic [63:0] f_data  = 64'd0;

    (* anyconst *) logic [7:0]    f_tc;
    (* anyconst *) logic [IW-1:0] f_cls;

    wire         f_acc   = rst_n && w_any && w_q_wr_ready;
    // an event packet (the drop report is the only PktTypeError one; the
    // .sby gives no class that type)
    wire         f_obeat = rst_n && monbus_valid && monbus_ready
                           && (monbus_packet[127:124] != PktTypeError);

    logic [3:0]  f_below;
    always_comb begin
        f_below = 4'd0;
        for (int i = 0; i < N_CAND; i++) begin
            if (IW'(i) < f_cls) f_below = f_below + 4'(ev_fire[i]);
        end
    end

    always_ff @(posedge clk) begin
        f_past <= 1'b1;
        f_t    <= f_t + 8'd1;
        if (f_acc) f_in <= f_in + 8'(w_fire_n);
        if (f_obeat) f_out <= f_out + 8'd1;
        if (rst_n) f_occ <= f_occ + 8'(w_q_wr_valid && w_q_wr_ready)
                                  - 8'(w_q_rd_valid && w_q_rd_ready);
        if (f_acc && (f_t == f_tc) && ev_fire[f_cls]) begin
            f_armed <= 1'b1;
            f_need  <= f_in + 8'(f_below);
            f_data  <= ev_data[f_cls];
        end
    end

    // ---- environment ----
    always_comb begin
        assume (f_cls < IW'(N_CAND));
        // one reset, at the start (the counters above count from it)
        assume (rst_n == f_past);
        assume (i_mon_time == 64'(f_t));
        for (int i = 0; i < N_CAND; i++) begin
            for (int b = 0; b < 64; b++) begin
                if (b >= f_w(i)) assume (!ev_data[i][b]);
            end
        end
        if (rpt_push) assume (!w_any && drained);
    end

    // ---- properties ----
    always_comb begin
        if (f_past && rst_n) begin
            if (f_armed && f_obeat && (f_out == f_need)) begin
                ap_tagged: assert ((monbus_packet ==
                    create_monitor_packet(EV_PTYPE[4*f_cls +: 4], PROTOCOL,
                                          EV_CODE[8*f_cls +: 8], 9'd0, UNIT_ID,
                                          AGENT_ID, f_data))
                    && (monbus_timestamp == 64'(f_tc)));
            end
            ap_no_invent: assert (f_out <= f_in);
            if (drained) ap_drained: assert (f_out == f_in);
            ap_loss_full: assert ((lost_n == ((w_any && !w_q_wr_ready) ? w_fire_n : 4'd0))
                                  && (w_q_wr_ready == (f_occ < 8'(DEPTH))));
        end
    end

    logic             f_hold = 1'b0;
    monitor_packet_t  f_hold_pkt;
    always_ff @(posedge clk) begin
        f_hold     <= rst_n && monbus_valid && !monbus_ready;
        f_hold_pkt <= monbus_packet;
    end
    always_comb begin
        if (f_past && rst_n && f_hold)
            ap_out_hold: assert (monbus_valid && (monbus_packet == f_hold_pkt));
    end

    // ---- non-vacuity ----
    always_comb begin
        if (f_past && rst_n) begin
            // the tagged event is the last of a three-class group
            cp_tagged_last: cover (f_armed && f_obeat && (f_out == f_need)
                                   && (f_cls == IW'(N_CAND - 1)) && (f_need >= 8'd2));
            cp_loss: cover (lost_n != 4'd0);
            cp_report: cover (monbus_valid && monbus_ready
                              && (monbus_packet[127:124] == PktTypeError));
        end
    end
`endif

// mon_merge_props.svh -- spliced before endmodule of jet_prime_mon_merge by
// formal/jet-prime/jet_prime_mon_merge/Makefile. Not an include file for
// the RTL: the RTL carries no assertions.
//
// From reset, CLIENTS=3 (the module default, jet_prime_top's count).
// Each client lands in its own two-deep skid; the round-robin picks among
// the skid heads into the output register.
//
//   ap_one_grant   at most one skid head is taken in a cycle
//   ap_count       packets in - packets out <= 2*CLIENTS + 1 (the skids
//                  and the output register; nothing is created)
//   ap_tagged      one packet, chosen freely (client f_c taken in cycle
//                  f_tc), leaves as client f_c's f_need-th output packet
//                  with its packet and timestamp: per-client order kept,
//                  nothing lost or bent (the output's source is r_last)
//   ap_rr_bound    a waiting skid head is passed over at most CLIENTS-1
//                  times (the round-robin is a rotation; a fixed priority
//                  or a reflection that repeats one client starves another
//                  at a non-symmetric request set)
//   ap_no_idle     a cycle that could load the output with a head waiting
//                  is followed by a valid output (no idle grant)
//   ap_lone_rate   a client streaming alone into a ready consumer is never
//                  refused (one packet a cycle)
//
// Environment: a reset first; each client holds valid, packet and
// timestamp until taken (valid/ready).

`ifdef FORMAL
    logic        f_past  = 1'b0;
    logic [7:0]  f_t     = 8'd0;
    logic [7:0]  f_in    = 8'd0;
    logic [7:0]  f_out   = 8'd0;
    logic [7:0]  f_in_c  = 8'd0;   // client f_c's packets in
    logic [7:0]  f_out_c = 8'd0;   // client f_c's packets out
    logic        f_armed = 1'b0;
    logic [7:0]  f_need  = 8'd0;
    monitor_packet_t   f_pkt;
    monbus_timestamp_t f_ts;
    logic [3:0]  f_skip [CLIENTS];
    logic        f_idle_chk = 1'b0;
    logic [1:0]  f_lone = 2'd0;    // cycles client f_c has streamed alone

    (* anyconst *) logic [7:0]    f_tc;
    (* anyconst *) logic [CW-1:0] f_c;

    logic [3:0]  f_in_n;
    logic [3:0]  f_take_n;
    logic        f_head_any;
    logic        f_others;
    always_comb begin
        f_in_n     = 4'd0;
        f_take_n   = 4'd0;
        f_head_any = 1'b0;
        f_others   = 1'b0;
        for (int i = 0; i < CLIENTS; i++) begin
            f_in_n     = f_in_n + 4'(in_valid[i] && in_ready[i]);
            f_take_n   = f_take_n + 4'(w_h_valid[i] && w_h_ready[i]);
            f_head_any = f_head_any | w_h_valid[i];
            if (CW'(i) != f_c) f_others = f_others | in_valid[i] | w_h_valid[i];
        end
    end
    wire f_obeat = mon_valid && mon_ready;

    // client contract: hold until taken
    logic              f_pv [CLIENTS];
    monitor_packet_t   f_pp [CLIENTS];
    monbus_timestamp_t f_pt [CLIENTS];
    always_ff @(posedge aclk) begin
        f_past <= 1'b1;
        f_t    <= f_t + 8'd1;
        for (int i = 0; i < CLIENTS; i++) begin
            f_pv[i] <= aresetn && in_valid[i] && !in_ready[i];
            f_pp[i] <= in_packet[i];
            f_pt[i] <= in_timestamp[i];
            if (!aresetn || w_h_ready[i]) f_skip[i] <= 4'd0;
            else if (w_h_valid[i] && (f_take_n != 4'd0) && (f_skip[i] != 4'hF))
                f_skip[i] <= f_skip[i] + 4'd1;
        end
        if (aresetn) begin
            f_in  <= f_in + 8'(f_in_n);
            f_out <= f_out + 8'(f_obeat);
            if (in_valid[f_c] && in_ready[f_c]) f_in_c <= f_in_c + 8'd1;
            if (f_obeat && (r_last == f_c)) f_out_c <= f_out_c + 8'd1;
        end
        if (aresetn && (f_t == f_tc) && in_valid[f_c] && in_ready[f_c]) begin
            f_armed <= 1'b1;
            f_need  <= f_in_c;
            f_pkt   <= in_packet[f_c];
            f_ts    <= in_timestamp[f_c];
        end
        f_idle_chk <= aresetn && w_load && f_head_any;
        // client f_c alone, valid every cycle, consumer always ready
        if (aresetn && in_valid[f_c] && !f_others && mon_ready)
            f_lone <= (f_lone == 2'd3) ? 2'd3 : f_lone + 2'd1;
        else
            f_lone <= 2'd0;
    end

    always_comb begin
        assume (32'(f_c) < CLIENTS);
        // one reset, at the start (the counters above count from it)
        assume (aresetn == f_past);
        for (int i = 0; i < CLIENTS; i++) begin
            if (f_past && f_pv[i] && aresetn)
                assume (in_valid[i] && (in_packet[i] == f_pp[i])
                        && (in_timestamp[i] == f_pt[i]));
        end
    end

    always_comb begin
        if (f_past && aresetn) begin
            ap_one_grant: assert (f_take_n <= 4'd1);
            ap_count: assert ((f_in - f_out) <= 8'(2 * CLIENTS + 1));
            if (f_armed && f_obeat && (r_last == f_c) && (f_out_c == f_need))
                ap_tagged: assert ((mon_packet == f_pkt) && (mon_timestamp == f_ts));
            for (int i = 0; i < CLIENTS; i++)
                ap_rr_bound: assert (f_skip[i] <= 4'(CLIENTS - 1));
            if (f_idle_chk)
                ap_no_idle: assert (mon_valid);
            if ((f_lone == 2'd3) && in_valid[f_c] && !f_others && mon_ready)
                ap_lone_rate: assert (in_ready[f_c]);
        end
    end

    always_comb begin
        if (f_past && aresetn) begin
            // a head passed over twice while the others take turns
            cp_skip2: cover (f_skip[0] == 4'd2 || f_skip[1] == 4'd2 || f_skip[2] == 4'd2);
            cp_tagged: cover (f_armed && f_obeat && (r_last == f_c) && (f_need >= 8'd2));
            cp_lone: cover (f_lone == 2'd3 && in_ready[f_c] && in_valid[f_c]);
            cp_backlog: cover ((f_in - f_out) >= 8'd5);
        end
    end
`endif

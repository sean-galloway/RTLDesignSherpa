// monlite_drop_props.svh -- spliced before endmodule of l1_monlite,
// jet_monlite, jet_prime_monlite and onyx_monlite by the Makefiles in
// formal/{common-ip/l1_monlite,jet/jet_monlite,jet-prime/jet_prime_monlite,
// onyx/onyx_monlite}. Not an include file for the RTL: the RTL carries no
// assertions.
//
// The lost-event count (cache-ip common-ip BUG-002). Each cycle the observer
// loses w_lost events; r_dropped is the 8-bit count of them, saturating at
// 0xFF, cleared when the drop report goes out (w_drop_rpt). The four
// monlites share the names. Contract, from any state:
//
//   next r_dropped = min(0xFF, r_dropped + w_lost)   unless the report went
//
// The flop's initial value is free (setundef -init in the .sby), so the
// solver starts at any count, 0xFD included, and a cycle that loses three
// events there is reached in two steps.

`ifdef FORMAL
    logic       f_past = 1'b0;
    logic       f_live = 1'b0;
    logic       f_rpt  = 1'b0;
    logic [8:0] f_sum  = 9'd0;
    logic [7:0] f_prev = 8'd0;
    always_ff @(posedge clk) begin
        f_past <= 1'b1;
        f_live <= rst_n;
        f_rpt  <= w_drop_rpt;
        f_sum  <= 9'(r_dropped) + 9'(w_lost);
        f_prev <= r_dropped;
    end
    wire f_chk = f_past && f_live && rst_n && !f_rpt;

    always_comb begin
        if (f_chk)
            ap_drop_sat: assert (r_dropped == (f_sum[8] ? 8'hFF : f_sum[7:0]));
        // non-vacuity: the BUG-002 case, a count at or below 0xFD that
        // loses enough events in one cycle to carry out of 8 bits
        cp_drop_carry: cover (f_chk && f_sum[8] && (f_prev <= 8'hFD));
    end
`endif

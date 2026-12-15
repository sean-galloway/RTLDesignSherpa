    // ---- formal: the adaptive switch's starvation bound with no batch cap
    //      (spliced by formal/mc_common/mc_dir_adapt; memory-controllers
    //      MC-045). Not part of the RTL. ----
`ifdef FORMAL
    // f_da_wait: consecutive cycles the direction NOT holding the bus has had
    // live work and a column request, with the bus unturned. Clears when
    // either drops or the bus turns.
    reg [3:0] f_da_pv = 4'd0;
    reg       f_da_dir_q;
    reg [7:0] f_da_wait;
    // the waiting side has live work (a head record: the core's own
    // r_oth_wait counts from it) AND a column request standing
    logic     f_da_rd_live, f_da_wr_live;
    always_comb begin
        f_da_rd_live = 1'b0; f_da_wr_live = 1'b0;
        for (int fb = 0; fb < NUM_BANKS; fb++) begin
            if (rd_head_i[fb].vld) f_da_rd_live = 1'b1;
            if (wr_head_i[fb].vld) f_da_wr_live = 1'b1;
        end
    end
    wire      f_da_oth_col = r_dir ? (w_rd_col_any && f_da_rd_live) : (w_wr_col_any && f_da_wr_live);
    always @(posedge aclk) begin
        if (f_da_pv != 4'hF) f_da_pv <= f_da_pv + 4'd1;
        f_da_dir_q <= r_dir;
        if (!aresetn)                          f_da_wait <= 8'd0;
        else if (r_dir != f_da_dir_q)          f_da_wait <= {7'd0, f_da_oth_col};   // the bus turned: a new waiting side
        else if (!f_da_oth_col)                f_da_wait <= 8'd0;
        else if (f_da_wait != 8'hFF)           f_da_wait <= f_da_wait + 8'd1;
    end
    // DA_STARVE: the bus turns to a waiting side with a standing column
    // request within dir_starve_i + 2 cycles (the counter's compare is
    // registered, then the register turns): the bound the batch cap gave
    // before granite set it to 0. Mutant da_mutant (the starvation term
    // removed from the switch) must fail.
    always @(posedge aclk) if (aresetn && DIR_ADAPT && dir_adapt_en_i && (f_da_pv >= 4'd3)) begin
        if (r_dir == f_da_dir_q)
            assert (f_da_wait <= 8'(dir_starve_i) + 8'd2);
    end
    // non-vacuity: a waiting side reaches the bound and the bus turns to it
    always @(posedge aclk) if (aresetn && DIR_ADAPT && (f_da_pv >= 4'd3)) begin
        cover ((r_dir != f_da_dir_q) && (f_da_wait >= 8'(dir_starve_i)));
    end
`endif

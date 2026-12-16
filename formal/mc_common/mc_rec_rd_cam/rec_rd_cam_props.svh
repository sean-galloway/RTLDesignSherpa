    // ---- formal: the same-id gate as bursts ahead (spliced by
    //      formal/mc_common/mc_rec_rd_cam; memory-controllers MC-043 early
    //      request). Not part of the RTL. ----
`ifdef FORMAL
    always @(posedge aclk) if (aresetn) begin
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            if (r_valid[i]) begin
                automatic logic [AHW-1:0]         f_sum = '0;
                automatic logic [NUM_ENTRIES-1:0] f_sm  = '0;
                for (int k = 0; k < NUM_ENTRIES; k++)
                    if (r_valid[k] && (k != i) && (r_id[k] == r_id[i]) && r_older[k][i]) begin
                        f_sum   = f_sum + AHW'(r_left[k]);
                        f_sm[k] = 1'b1;
                    end
                // AHEAD_EXACT: bursts ahead = the bursts not yet issued of
                // every older live record of my id
                assert (r_ahead[i] == f_sum);
                // TOT_EXACT: ... plus my own -- the total the insert reads
                // (w_tot_e: the stored r_tot, or r_ahead + r_left under
                // TOT_SPLIT, which builds no r_tot; ISS_REG is 0 here)
                assert (w_tot_e[i] == f_sum + AHW'(r_left[i]));
                // SM_EXACT: the same-id row names exactly those records
                assert (r_sm[i] == f_sm);
                // SID_AHEAD: the gate is "bursts ahead"
                assert (r_sid[i] == (r_ahead[i] != '0));
            end
            // HINT_GATED: an early-request hint only on a gated record
            if (sch_gp1_nx_o[i]) assert (r_valid[i] && r_sid[i]);
        end
    end
    always @(posedge aclk) if (aresetn) begin
        cover (|(r_gsoon & r_valid));
        cover (|sch_gp1_nx_o);
        for (int i = 0; i < NUM_ENTRIES; i++)
            cover (r_valid[i] && (r_ahead[i] >= AHW'(3)));
    end
`endif

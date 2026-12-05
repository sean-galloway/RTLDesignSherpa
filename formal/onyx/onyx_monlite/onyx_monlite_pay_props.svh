// onyx_monlite_pay_props.svh -- spliced before endmodule of onyx_monlite by
// formal/onyx/onyx_monlite/Makefile, after the shared drop-count properties
// (formal/common-ip/l1_monlite/monlite_drop_props.svh). Not an include file
// for the RTL: the RTL carries no assertions.
//
// The per-class queues store only the fields a class's packet carries
// (c_pay, cls_pay_w(c) bits of it) and rebuild the 64-bit payload at the
// head (unpack_pay). That is an index transform, so it is checked against
// an independent reference: the payload each class carried before the
// queues, written out field by field from the same registered event taps.
//
//   ap_pay_roundtrip: for every class, rebuilding the stored fields gives
//   the reference payload, whatever the taps carry this cycle.
//
// Mutation-checked (2026-12-05), each failing this property at the base
// case and passing once restored: DT and PD swapped in unpack_pay's gather
// arm; one bit fewer of the gather latency stored (cls_pay_w SLOT_W + 17);
// TXN_START's class field placed at bit 4, not 5; READ_WASTED's port taken
// as the class index (c << 12, not (c - N_PORTS) << 12). LOCK_WAIT is a class
// per requester since the stamp change (2026-12-05); its rebuilt port is
// mutation-checked too (c - CL_LW taken as 0).

`ifdef FORMAL
    // the environment: onyx_ccu's slots are below SLOTS. A gather slot past
    // the array makes r_grant_cyc's read undefined, and the solver resolves
    // the RTL's read and this reference's read independently (the first
    // run's counterexample: gather slot 19 at SLOTS 18)
    always_comb begin
        for (int p = 0; p < N_PORTS; p++)
            am_gather_slot: assume (32'(r_ev_gather_slot[p]) < SLOTS);
    end

    logic [63:0] f_ref [N_CL];
    always_comb begin
        for (int p = 0; p < N_PORTS; p++) begin
            f_ref[p] = 64'(r_ev_gather_slot[p]) | (64'(r_ev_gather_dt[p]) << 8)
                     | (64'(r_ev_gather_pd[p]) << 9) | (64'(p) << 12)
                     | (64'(16'(i_mon_time - r_grant_cyc[r_ev_gather_slot[p]])) << 16);
            f_ref[N_PORTS + p] = 64'(p) << 12;
        end
        f_ref[CL_MEM] = 64'(r_ev_mem_ar_slot);
        f_ref[CL_TXN] = 64'(r_ev_grant_port) | (64'(r_ev_grant_cls) << 5) | (64'(r_ev_grant_slot) << 8);
        f_ref[CL_ABS] = 64'(r_ev_absorb_slot);
        f_ref[CL_WB]  = 64'(r_ev_wb_port);
        for (int d = 0; d < N_REQ; d++)
            f_ref[CL_LW + d] = 64'(d) | (64'(r_lw_dur[d]) << 8);
    end

    for (genvar fc = 0; fc < N_CL; fc++) begin : g_f_pay
        localparam int FW = cls_pay_w(fc);
        wire [PAY_W-1:0] f_stored = PAY_W'(c_pay[fc][FW-1:0]);
        always_comb begin
            ap_pay_roundtrip: assert (unpack_pay(fc, f_stored) == f_ref[fc]);
        end
    end
`endif

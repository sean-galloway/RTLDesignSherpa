// rec_wr_cam_props.svh -- spliced into
// projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_rec_wr_cam.sv before
// endmodule by this directory's Makefile (FLAT_SPLICE). Not an include file for
// the RTL: the RTL carries no assertions (Micro Architect rule); spliced, the
// properties see the CAM's real internal nets.
//
// MC-043 c22, out-of-order W-slot reclaim (formal_rec_wr_cam.sv POOL): the
// successor of the retired a_reclaim (pool_head_o <= P, false once slots free
// out of order). Mutants (checked once, 2026-12-13): free at commit instead of
// at fetch-last (a_slot_reuse fails); no re-reservation after a burst
// completes (a_slot_rsv fails).
`ifdef FORMAL
    // c22 reclaim property (formal_rec_wr_cam POOL): a slot is never
    // re-reserved while it holds a filled burst whose last beat has not been
    // fetched. f_held shadows "holds an undrained burst" from the fill
    // completion to the fetch-last. Mutant: free at commit.
    logic [N_SRAM_SLOTS-1:0] f_held;
    always @(posedge aclk) begin
      if (!aresetn) f_held <= '0;
      else begin
        if (w_fetch_last) f_held[w_dq_sslot] <= 1'b0;
        if (w_fcomp)      f_held[r_fslot]    <= 1'b1;
      end
    end
    always @(posedge aclk) begin
      if (aresetn) begin
        if ((!r_fsv || w_fcomp) && w_any_free) a_slot_reuse: assert (!f_held[w_pick]);
        if (r_fsv)                             a_slot_rsv:   assert (!f_held[r_fslot] || w_fcomp);
      end
    end
`endif

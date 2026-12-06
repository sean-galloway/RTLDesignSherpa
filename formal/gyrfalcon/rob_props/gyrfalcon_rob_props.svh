// gyrfalcon_rob_props.svh -- spliced into
// projects/components/riscv-ip/gyrfalcon-rv32ima/rtl/fub/gyrfalcon_rob.sv
// before endmodule by formal/gyrfalcon/rob_props/Makefile (FLAT_SPLICE), so
// the properties see the ROB's pointers while the RTL carries no assertions
// (Micro Architect rule).  riscv-ip/gyrfalcon-rv32ima TASK-003, PRD §5 "in-order
// commit: ROB indices retire in allocation order, and nothing retires twice
// or is skipped".
//
// The environment is a shadow queue of the instructions in flight, oldest
// first, each with what the head reports {pc, rd, pd, pd_old, done, exc,
// ckpt, next_pc, mispredict}.  Every ROB input is free and is assumed to be
// what gyrfalcon_core drives:
//   - allocation in order, slot 1 only with slot 0, never with a flush or a
//     restore, only into free entries;
//   - retire_cnt 0..2 of what is there; a flush only with slot 0 alone;
//   - a restore names a live entry no younger retires past (the branch
//     stays until it commits);
//   - a completion names a live entry, three ports three entries.
// The allocation payload is free, so the solver can give every instruction
// its own pc: an entry reported out of order, twice, or skipped shows as a
// head that is not the shadow's oldest.
//
// Properties:
//   ro_head_*   -- the head and the entry behind it are the two oldest
//                  instructions in flight, with their own payload, done and
//                  completion state;
//   ro_valid    -- head_valid / empty / free_cnt count exactly what is in
//                  flight (nothing retires from an empty buffer, nothing is
//                  lost);
//   ro_idx      -- head_idx and alloc_idx are the shadow's, so a completion
//                  the core routes by index lands on its own instruction.

`ifdef FORMAL
    localparam int F_RE = ROB_ENTRIES;

    logic [RW:0]               f_sh, f_st;
    logic [F_RE-1:0]           f_done, f_misp, f_ck;
    logic [F_RE-1:0][31:0]     f_pc, f_npc;
    logic [F_RE-1:0][4:0]      f_rd;
    logic [F_RE-1:0][PW-1:0]   f_pd, f_po;
    logic [F_RE-1:0][3:0]      f_exc;

    logic [RW:0] f_cnt;
    assign f_cnt = f_st - f_sh;

    function automatic logic [RW-1:0] f_ix(input logic [RW:0] base, input int o);
        logic [RW:0] t;
        t = base + (RW+1)'(o);
        return t[RW-1:0];
    endfunction

    // distance of an index from the head
    function automatic logic [RW:0] f_dist(input logic [RW-1:0] i, input logic [RW:0] sh);
        logic [RW-1:0] d;
        d = i - sh[RW-1:0];
        return {1'b0, d};
    endfunction

    logic [RW:0] f_ret;
    assign f_ret = (RW+1)'(retire_cnt);

    // ---- Environment (the core's rules) -----------------------------------
    always @* begin
        if (rst_n) begin
            assume (!alloc[1] || alloc[0]);
            if (flush || restore_valid) assume (alloc == 2'b00);
            assume ((f_cnt + (RW+1)'(alloc[0]) + (RW+1)'(alloc[1])) <= (RW+1)'(F_RE));
            assume (retire_cnt <= 2'd2);
            assume (f_ret <= f_cnt);
            if (flush) assume (retire_cnt <= 2'd1);
            if (restore_valid && !flush) begin
                assume (f_dist(restore_idx, f_sh) < f_cnt);
                assume (f_ret <= f_dist(restore_idx, f_sh));
            end
            for (int c = 0; c < 3; c++) begin
                if (cmp_valid[c]) assume (f_dist(cmp_idx[c], f_sh) < f_cnt);
                for (int d = c + 1; d < 3; d++)
                    if (cmp_valid[c] && cmp_valid[d]) assume (cmp_idx[c] != cmp_idx[d]);
            end
        end
    end

    // ---- Shadow update ------------------------------------------------------
    always_ff @(posedge clk) begin
        if (!rst_n) begin
            f_sh <= '0;
            f_st <= '0;
        end else if (adv) begin
            for (int c = 0; c < 3; c++) begin
                if (cmp_valid[c]) begin
                    f_done[cmp_idx[c]] <= 1'b1;
                    if (cmp_exc[c] != EXC_NONE) f_exc[cmp_idx[c]] <= cmp_exc[c];
                    if (cmp_set_npc[c]) begin
                        f_npc[cmp_idx[c]]  <= cmp_next_pc[c];
                        f_misp[cmp_idx[c]] <= cmp_mispredict[c];
                    end
                end
            end
            f_sh <= f_sh + f_ret;
            if (flush) begin
                f_st <= f_sh + f_ret;
            end else if (restore_valid) begin
                f_st <= f_sh + f_dist(restore_idx, f_sh) + 1'b1;
            end else begin
                for (int k = 0; k < 2; k++) begin
                    if (alloc[k]) begin
                        f_pc  [f_ix(f_st, k)] <= alloc_pc[k];
                        f_npc [f_ix(f_st, k)] <= alloc_next_pc[k];
                        f_rd  [f_ix(f_st, k)] <= alloc_rd[k];
                        f_pd  [f_ix(f_st, k)] <= alloc_pd[k];
                        f_po  [f_ix(f_st, k)] <= alloc_pd_old[k];
                        f_done[f_ix(f_st, k)] <= alloc_done[k];
                        f_exc [f_ix(f_st, k)] <= alloc_exc[k];
                        f_ck  [f_ix(f_st, k)] <= alloc_ckpt[k];
                        f_misp[f_ix(f_st, k)] <= 1'b0;
                    end
                end
                f_st <= f_st + (RW+1)'(alloc[0]) + (RW+1)'(alloc[1]);
            end
        end
    end

    // ---- Properties -------------------------------------------------------------
    always @* begin
        if (rst_n) begin
            ro_valid0:   assert (head_valid[0] == (f_cnt > (RW+1)'(0)));
            ro_valid1:   assert (head_valid[1] == (f_cnt > (RW+1)'(1)));
            ro_empty:    assert (empty == (f_cnt == '0));
            ro_free_cnt: assert (free_cnt == (RW+1)'(F_RE) - f_cnt);
            ro_head_idx: assert (head_idx == f_sh[RW-1:0]);
            for (int k = 0; k < 2; k++) begin
                ro_alloc_idx: assert (alloc_idx[k] == f_ix(f_st, k));
                if (f_cnt > (RW+1)'(k)) begin
                    ro_head_pc:   assert (head_pc[k]         == f_pc[f_ix(f_sh, k)]);
                    ro_head_rd:   assert (head_rd[k]         == f_rd[f_ix(f_sh, k)]);
                    ro_head_pd:   assert (head_pd[k]         == f_pd[f_ix(f_sh, k)]);
                    ro_head_po:   assert (head_pd_old[k]     == f_po[f_ix(f_sh, k)]);
                    ro_head_done: assert (head_done[k]       == f_done[f_ix(f_sh, k)]);
                    ro_head_exc:  assert (head_exc[k]        == f_exc[f_ix(f_sh, k)]);
                    ro_head_ck:   assert (head_ckpt[k]       == f_ck[f_ix(f_sh, k)]);
                    ro_head_npc:  assert (head_next_pc[k]    == f_npc[f_ix(f_sh, k)]);
                    ro_head_misp: assert (head_mispredict[k] == f_misp[f_ix(f_sh, k)]);
                end
            end
        end
    end

    // ---- Inductive strengthening ----------------------------------------------
    // Every live entry's stored fields are the shadow's (the head views above
    // read two of them), and the pointers agree: true invariants that make
    // the set inductive.
    always @* begin
        if (rst_n) begin
            hs_cnt:  assert (f_cnt <= (RW+1)'(F_RE));
            hs_head: assert (r_head == f_sh);
            hs_tail: assert (r_tail == f_st);
            for (int o = 0; o < F_RE; o++) begin
                if ((RW+1)'(o) < f_cnt) begin
                    hs_pc:   assert (r_pc[f_ix(f_sh, o)]      == f_pc[f_ix(f_sh, o)]);
                    hs_rd:   assert (r_rd[f_ix(f_sh, o)]      == f_rd[f_ix(f_sh, o)]);
                    hs_pd:   assert (r_pd[f_ix(f_sh, o)]      == f_pd[f_ix(f_sh, o)]);
                    hs_po:   assert (r_pd_old[f_ix(f_sh, o)]  == f_po[f_ix(f_sh, o)]);
                    hs_done: assert (r_done[f_ix(f_sh, o)]    == f_done[f_ix(f_sh, o)]);
                    hs_exc:  assert (r_exc[f_ix(f_sh, o)]     == f_exc[f_ix(f_sh, o)]);
                    hs_ck:   assert (r_ckpt[f_ix(f_sh, o)]    == f_ck[f_ix(f_sh, o)]);
                    hs_npc:  assert (r_next_pc[f_ix(f_sh, o)] == f_npc[f_ix(f_sh, o)]);
                    hs_misp: assert (r_mispred[f_ix(f_sh, o)] == f_misp[f_ix(f_sh, o)]);
                end
            end
        end
    end

    // ---- Covers -----------------------------------------------------------------
    always @* begin
        if (rst_n) begin
            cp_full:           cover (f_cnt == (RW+1)'(F_RE));
            cp_wrap_pair:      cover (adv && alloc == 2'b11 && f_ix(f_st, 1) == '0);
            cp_retire2:        cover (adv && retire_cnt == 2'd2);
            cp_restore_retire: cover (adv && restore_valid && !flush && retire_cnt != 2'd0 &&
                                      f_cnt > f_dist(restore_idx, f_sh) + (RW+1)'(1));
            cp_flush_full:     cover (adv && flush && f_cnt == (RW+1)'(F_RE));
            cp_cmp3:           cover (adv && cmp_valid == 3'b111);
        end
    end
`endif

// gyrfalcon_rename_props.svh -- spliced into
// projects/components/riscv-ip/gyrfalcon-rv32ima/rtl/fub/gyrfalcon_rename.sv
// before endmodule by formal/gyrfalcon/rename_props/Makefile (FLAT_SPLICE), so
// the properties see the rename state while the RTL carries no assertions
// (Micro Architect rule).  riscv-ip/gyrfalcon-rv32ima TASK-003, PRD §5.
//
// The environment is a shadow ROB: the instructions in flight, oldest
// first, each with {has_rd, rd, pd, pd_old, written, checkpoint, its id},
// plus the committed architectural map and the checkpoint ring.  Every
// rename input is free and is assumed to be what gyrfalcon_core drives:
//   - dispatch in order, slot 1 only with slot 0, never on a flush or a
//     restore, and only into ROB space (alloc = dispatch & has_rd);
//   - at most one checkpoint per pair, into the ring's tail, never into a
//     full ring (ckpt_slot = "after slot 1");
//   - commits from the head, slot 1 only with slot 0, a register-writing
//     instruction only once its result is written, the commit_* operands
//     its own; with a restore, only instructions older than the branch;
//   - a restore names the checkpoint of a live branch, and kills every
//     younger instruction; a flush kills everything not committing;
//   - a CDB write is for a live producer not yet written, two CDBs for two
//     different producers.
// Whether the core keeps those rules is core_props's job (every completion
// and CDB write is for a live entry); here they are the contract.
//
// Properties (PRD §5):
//   recovery correctness -- at every cycle, after restores and flushes
//     alike, the speculative map is the committed map with the in-flight
//     instructions' renames applied in program order (rp_spec_map), and the
//     committed map is the shadow's (rp_com_map);
//   free-list conservation -- every physical register is in exactly one of
//     {map table, free list, in-flight old mapping}, for the speculative
//     state (fp_spec_part) and the committed state (fp_com_part); the
//     in-flight allocations sit in the free list's [chead, head) in program
//     order (fp_inflight, fp_head); the committed window is exactly full
//     (fp_window); free_cnt counts what is free (fp_free_cnt);
//   rename lookups -- a dispatching slot's ps1 / ps2 / pd_old are the
//     sequential map's, slot 1 through slot 0's bypass (rp_lookup_*);
//   busy-bit soundness -- a source reported ready is not owed a result
//     (bp_rdy_*), a producer not yet written is busy (bp_busy), a mapped
//     register with no producer owed is not busy (bp_idle: the liveness
//     half; a stuck busy bit is a hang).

`ifdef FORMAL
    localparam int F_RE = ROB_ENTRIES;

    // ---- Shadow ROB -------------------------------------------------------
    logic [FW:0]               f_sh, f_st;          // head, tail
    logic [F_RE-1:0]           f_hrd, f_wr, f_ck;
    logic [F_RE-1:0][4:0]      f_rd;
    logic [F_RE-1:0][PW-1:0]   f_pd, f_po;
    logic [F_RE-1:0][CKW-1:0]  f_ckid;
    logic [31:0][PW-1:0]       f_cmap;              // committed architectural map
    logic [CKW:0]              f_ckh, f_ckt;        // checkpoint ring

    // Free choices (undriven: setundef -anyseq frees them every cycle)
    logic [1:0]                f_fire;              // slot dispatches
    logic [1:0]                f_cks;               // slot's instruction checkpoints
    logic [1:0]                f_ncom;              // instructions committing
    logic [1:0][FW-1:0]        f_cdbe;              // CDB c's producer, offset from head

    logic [FW:0]               f_cnt;
    assign f_cnt = f_st - f_sh;

    function automatic logic [FW-1:0] f_ix(input logic [FW:0] base, input int o);
        logic [FW:0] t;
        t = base + (FW+1)'(o);
        return t[FW-1:0];
    endfunction

    // Offset of the restoring branch (the live entry holding restore_id)
    logic          f_rs_found;
    logic [FW:0]   f_rs_off;
    always_comb begin
        f_rs_found = 1'b0;
        f_rs_off   = '0;
        for (int o = 0; o < F_RE; o++) begin
            if ((FW+1)'(o) < f_cnt && f_ck[f_ix(f_sh, o)] &&
                (f_ckid[f_ix(f_sh, o)] == restore_id)) begin
                f_rs_found = 1'b1;
                f_rs_off   = (FW+1)'(o);
            end
        end
    end

    // The sequential map: committed map + in-flight renames, oldest first
    logic [31:0][PW-1:0] f_emap;
    always_comb begin
        f_emap = f_cmap;
        for (int o = 0; o < F_RE; o++) begin
            if ((FW+1)'(o) < f_cnt && f_hrd[f_ix(f_sh, o)])
                f_emap[f_rd[f_ix(f_sh, o)]] = f_pd[f_ix(f_sh, o)];
        end
    end

    // A result owed: a live producer not yet written
    function automatic logic f_owed(input logic [PW-1:0] p,
                                    input logic [FW:0] sh, input logic [FW:0] cnt,
                                    input logic [F_RE-1:0] hrd, input logic [F_RE-1:0] wr,
                                    input logic [F_RE-1:0][PW-1:0] pd);
        logic r;
        r = 1'b0;
        for (int o = 0; o < F_RE; o++) begin
            logic [FW:0] t;
            t = sh + (FW+1)'(o);
            if ((FW+1)'(o) < cnt && hrd[t[FW-1:0]] && !wr[t[FW-1:0]] &&
                (pd[t[FW-1:0]] == p)) r = 1'b1;
        end
        return r;
    endfunction

    // In-flight allocations and each one's rank among them
    logic [FW:0]               f_nalloc;
    logic [F_RE-1:0][FW:0]     f_rank;              // by offset from head
    always_comb begin
        f_nalloc = '0;
        for (int o = 0; o < F_RE; o++) begin
            f_rank[o] = f_nalloc;
            if ((FW+1)'(o) < f_cnt && f_hrd[f_ix(f_sh, o)]) f_nalloc = f_nalloc + 1'b1;
        end
    end

    logic [CKW:0] f_ck_pops;
    always_comb begin
        f_ck_pops = '0;
        for (int k = 0; k < 2; k++)
            if (2'(k) < f_ncom && f_ck[f_ix(f_sh, k)]) f_ck_pops = f_ck_pops + 1'b1;
    end

    logic f_rs;     // a restore that takes effect
    assign f_rs = CKPT_EN && restore && !flush;

    // ---- Environment (the core's rules) -----------------------------------
    always @* begin
        if (rst_n) begin
            // dispatch
            assume (alloc == (f_fire & has_rd));
            assume (!f_fire[1] || f_fire[0]);
            for (int s = 0; s < 2; s++) assume (!has_rd[s] || (rd[s] != 5'd0));
            if (flush || restore) assume (f_fire == 2'b00);
            if (!CKPT_EN) assume (!restore && (f_cks == 2'b00));
            assume ((f_cnt + (FW+1)'(f_fire[0]) + (FW+1)'(f_fire[1])) <= (FW+1)'(F_RE));
            // checkpoints
            assume (!(f_fire[1] && f_cks[0] && f_cks[1]));
            assume (ckpt_save == ((f_fire[0] && f_cks[0]) || (f_fire[1] && f_cks[1])));
            assume (ckpt_slot == !(f_fire[0] && f_cks[0]));
            assume (ckpt_id == f_ckt[CKW-1:0]);
            if (ckpt_save) assume ((f_ckt - f_ckh) < (CKW+1)'(NUM_CKPT));
            // commits
            assume (f_ncom <= 2'd2);
            assume ((FW+1)'(f_ncom) <= f_cnt);
            for (int k = 0; k < 2; k++) begin
                if (2'(k) < f_ncom) begin
                    assume (commit_alloc[k] == f_hrd[f_ix(f_sh, k)]);
                    assume (commit_rd[k]     == f_rd[f_ix(f_sh, k)]);
                    assume (commit_pd[k]     == f_pd[f_ix(f_sh, k)]);
                    assume (commit_pd_old[k] == f_po[f_ix(f_sh, k)]);
                    if (f_hrd[f_ix(f_sh, k)]) assume (f_wr[f_ix(f_sh, k)]);
                end else begin
                    assume (!commit_alloc[k]);
                end
            end
            // restore: a live branch's checkpoint; commits only older
            if (f_rs) begin
                assume (f_rs_found);
                assume ((FW+1)'(f_ncom) <= f_rs_off);
            end
            // CDB writes
            for (int c = 0; c < 2; c++) begin
                if (cdb_valid[c]) begin
                    assume ((FW+1)'(f_cdbe[c]) < f_cnt);
                    assume (f_hrd[f_ix(f_sh, f_cdbe[c])] && !f_wr[f_ix(f_sh, f_cdbe[c])]);
                    assume (cdb_tag[c] == f_pd[f_ix(f_sh, f_cdbe[c])]);
                end
            end
            if (cdb_valid[0] && cdb_valid[1]) assume (f_cdbe[0] != f_cdbe[1]);
        end
    end

    // ---- Shadow update ------------------------------------------------------
    always_ff @(posedge clk) begin
        if (!rst_n) begin
            f_sh  <= '0;
            f_st  <= '0;
            f_ckh <= '0;
            f_ckt <= '0;
            f_hrd <= '0;
            f_wr  <= '0;
            f_ck  <= '0;
            for (int i = 0; i < 32; i++) f_cmap[i] <= PW'(i);
        end else if (adv) begin
            for (int k = 0; k < 2; k++) begin
                if (2'(k) < f_ncom && f_hrd[f_ix(f_sh, k)])
                    f_cmap[f_rd[f_ix(f_sh, k)]] <= f_pd[f_ix(f_sh, k)];
            end
            f_sh  <= f_sh + (FW+1)'(f_ncom);
            f_ckh <= f_ckh + f_ck_pops;
            for (int c = 0; c < 2; c++)
                if (cdb_valid[c]) f_wr[f_ix(f_sh, f_cdbe[c])] <= 1'b1;
            if (flush) begin
                f_st  <= f_sh + (FW+1)'(f_ncom);
                f_ckt <= f_ckh + f_ck_pops;
            end else if (f_rs) begin
                f_st  <= f_sh + f_rs_off + 1'b1;
                f_ckt <= f_ckh + {1'b0, restore_id - f_ckh[CKW-1:0]} + 1'b1;
            end else begin
                for (int s = 0; s < 2; s++) begin
                    if (f_fire[s]) begin
                        f_hrd [f_ix(f_st, s)] <= has_rd[s];
                        f_rd  [f_ix(f_st, s)] <= rd[s];
                        f_pd  [f_ix(f_st, s)] <= pd_new[s];
                        f_po  [f_ix(f_st, s)] <= pd_old[s];
                        f_wr  [f_ix(f_st, s)] <= 1'b0;
                        f_ck  [f_ix(f_st, s)] <= f_cks[s];
                        f_ckid[f_ix(f_st, s)] <= f_ckt[CKW-1:0];
                    end
                end
                f_st <= f_st + (FW+1)'(f_fire[0]) + (FW+1)'(f_fire[1]);
                if (ckpt_save) f_ckt <= f_ckt + 1'b1;
            end
        end
    end

    // ---- Properties -------------------------------------------------------------
    logic [1:0][PW-1:0] f_x1, f_x2, f_xo;      // expected lookups
    always_comb begin
        for (int s = 0; s < 2; s++) begin
            f_x1[s] = f_emap[rs1[s]];
            f_x2[s] = f_emap[rs2[s]];
            f_xo[s] = f_emap[rd[s]];
        end
        if (has_rd[0] && (rd[0] == rs1[1])) f_x1[1] = pd_new[0];
        if (has_rd[0] && (rd[0] == rs2[1])) f_x2[1] = pd_new[0];
        if (has_rd[0] && (rd[0] == rd[1]))  f_xo[1] = pd_new[0];
    end

    function automatic logic f_on_cdb(input logic [PW-1:0] p, input logic [1:0] v,
                                      input logic [1:0][PW-1:0] t);
        return (v[0] && (t[0] == p)) || (v[1] && (t[1] == p));
    endfunction

    always @* begin
        if (rst_n) begin
            // recovery correctness
            for (int i = 0; i < 32; i++) begin
                rp_com_map:  assert (r_com_map[i]  == f_cmap[i]);
                rp_spec_map: assert (r_spec_map[i] == f_emap[i]);
            end
            // rename lookups and ready soundness at dispatch
            for (int s = 0; s < 2; s++) begin
                if (f_fire[s]) begin
                    rp_lookup_ps1: assert (ps1[s] == f_x1[s]);
                    rp_lookup_ps2: assert (ps2[s] == f_x2[s]);
                    rp_lookup_old: assert (pd_old[s] == f_xo[s]);
                    if (rdy1[s]) bp_rdy_1: assert (!f_owed(ps1[s], f_sh, f_cnt, f_hrd, f_wr, f_pd) ||
                                                   f_on_cdb(ps1[s], cdb_valid, cdb_tag));
                    if (rdy2[s]) bp_rdy_2: assert (!f_owed(ps2[s], f_sh, f_cnt, f_hrd, f_wr, f_pd) ||
                                                   f_on_cdb(ps2[s], cdb_valid, cdb_tag));
                end
            end
            if (f_fire[1] && has_rd[0] && (rd[0] == rs1[1])) bp_rdy_byp1: assert (!rdy1[1]);
            if (f_fire[1] && has_rd[0] && (rd[0] == rs2[1])) bp_rdy_byp2: assert (!rdy2[1]);
            // busy bits
            for (int o = 0; o < F_RE; o++) begin
                if ((FW+1)'(o) < f_cnt && f_hrd[f_ix(f_sh, o)] && !f_wr[f_ix(f_sh, o)])
                    bp_busy: assert (r_busy[f_pd[f_ix(f_sh, o)]]);
            end
            for (int i = 0; i < 32; i++) begin
                if (!f_owed(f_emap[i], f_sh, f_cnt, f_hrd, f_wr, f_pd))
                    bp_idle: assert (!r_busy[f_emap[i]]);
            end
            // free list
            fp_window:   assert ((r_tail - r_chead) == (FW+1)'(F_RE));
            fp_head:     assert ((r_head - r_chead) == f_nalloc);
            fp_free_cnt: assert (free_cnt == (FW+1)'(F_RE) - f_nalloc);
            for (int o = 0; o < F_RE; o++) begin
                if ((FW+1)'(o) < f_cnt && f_hrd[f_ix(f_sh, o)])
                    fp_inflight: assert (r_fl[f_ix(r_chead, int'(f_rank[o]))] == f_pd[f_ix(f_sh, o)]);
            end
        end
    end

    // Partitions: every physical register exactly once.  Each side holds
    // exactly NUM_PREGS names (32 map entries plus ROB_ENTRIES: the whole
    // free-list array for the committed state, by fp_window; free-now plus
    // the in-flight old mappings for the speculative one, by fp_head), so
    // "every register named at least once" is "every register named exactly
    // once".  A union bitmap says it without counting.
    logic [NUM_PREGS-1:0] f_com_cov, f_spec_cov;
    always_comb begin
        f_com_cov  = '0;
        f_spec_cov = '0;
        for (int i = 0; i < 32; i++) begin
            f_com_cov[r_com_map[i]]   = 1'b1;
            f_spec_cov[r_spec_map[i]] = 1'b1;
        end
        for (int j = 0; j < F_RE; j++) begin
            f_com_cov[r_fl[j]] = 1'b1;
            if ((FW+1)'(j) < (r_tail - r_head)) f_spec_cov[r_fl[f_ix(r_head, j)]] = 1'b1;
            if ((FW+1)'(j) < f_cnt && f_hrd[f_ix(f_sh, j)]) f_spec_cov[f_po[f_ix(f_sh, j)]] = 1'b1;
        end
    end

    always @* begin
        if (rst_n) begin
            fp_com_part:  assert (&f_com_cov);
            fp_spec_part: assert (&f_spec_cov);
        end
    end

    // ---- Inductive strengthening ----------------------------------------------
    // True invariants that make the property set inductive (prove mode): the
    // shadow's own consistency, each in-flight old mapping and each live
    // checkpoint stated against the sequential prefix maps, and written
    // producers not busy.  pmap[o] is the map after the in-flight
    // instructions at offsets 0..o.
    logic [F_RE-1:0][31:0][PW-1:0] f_pmap;
    always_comb begin
        logic [31:0][PW-1:0] m;
        m = f_cmap;
        for (int o = 0; o < F_RE; o++) begin
            if ((FW+1)'(o) < f_cnt && f_hrd[f_ix(f_sh, o)]) m[f_rd[f_ix(f_sh, o)]] = f_pd[f_ix(f_sh, o)];
            f_pmap[o] = m;
        end
    end

    // live checkpoints: count, and each one's rank among them
    logic [CKW:0]              f_nck;
    logic [F_RE-1:0][CKW:0]    f_ckrank;
    always_comb begin
        f_nck = '0;
        for (int o = 0; o < F_RE; o++) begin
            f_ckrank[o] = f_nck;
            if ((FW+1)'(o) < f_cnt && f_ck[f_ix(f_sh, o)]) f_nck = f_nck + 1'b1;
        end
    end

    always @* begin
        if (rst_n) begin
            hs_cnt:   assert (f_cnt <= (FW+1)'(F_RE));
            // a committed producer was written before it committed
            for (int i = 0; i < 32; i++) hs_com_idle: assert (!r_busy[r_com_map[i]]);
            hs_ring:  assert ((f_ckt - f_ckh) == f_nck);
            hs_ring2: assert (f_nck <= (CKW+1)'(NUM_CKPT));
            for (int o = 0; o < F_RE; o++) begin
                if ((FW+1)'(o) < f_cnt) begin
                    if (f_hrd[f_ix(f_sh, o)]) begin
                        hs_rd:  assert (f_rd[f_ix(f_sh, o)] != 5'd0);
                        if (o == 0) hs_po0: assert (f_po[f_ix(f_sh, o)] == f_cmap[f_rd[f_ix(f_sh, o)]]);
                        if (o != 0) hs_po:  assert (f_po[f_ix(f_sh, o)] == f_pmap[(o == 0) ? 0 : o - 1][f_rd[f_ix(f_sh, o)]]);
                        if (f_wr[f_ix(f_sh, o)]) bp_written: assert (!r_busy[f_pd[f_ix(f_sh, o)]]);
                    end
                    if (f_ck[f_ix(f_sh, o)]) begin
                        hs_ckid: assert (f_ckid[f_ix(f_sh, o)] == f_ckh[CKW-1:0] + f_ckrank[o][CKW-1:0]);
                        if (!CKPT_EN) hs_nock: assert (1'b0);
                    end
                end
            end
        end
    end

    if (CKPT_EN) begin : f_ckchk
        always @* begin
            if (rst_n) begin
                for (int o = 0; o < F_RE; o++) begin
                    if ((FW+1)'(o) < f_cnt && f_ck[f_ix(f_sh, o)]) begin
                        hs_ck_head: assert (g_ckpt.r_ck_head[f_ckid[f_ix(f_sh, o)]] ==
                                            r_chead + f_rank[o] + (FW+1)'(f_hrd[f_ix(f_sh, o)]));
                        for (int i = 0; i < 32; i++)
                            hs_ck_map: assert (g_ckpt.r_ck_map[f_ckid[f_ix(f_sh, o)]][i] == f_pmap[o][i]);
                    end
                end
            end
        end
    end

    // ---- Covers -----------------------------------------------------------------
    always @* begin
        if (rst_n) begin
            cp_restore_commit: cover (f_rs && adv && (f_ncom != 2'd0));
            cp_restore_kills:  cover (f_rs && adv && (f_cnt > f_rs_off + (FW+1)'(2)));
            cp_flush_commit:   cover (flush && adv && (f_ncom == 2'd2) && (f_cnt > (FW+1)'(2)));
            cp_pair_same_rd:   cover (adv && f_fire == 2'b11 && has_rd == 2'b11 && rd[0] == rd[1]);
            cp_pair_byp:       cover (adv && f_fire == 2'b11 && has_rd[0] && rd[0] == rs1[1]);
            cp_head_wrap:      cover (adv && r_head[FW] && f_fire[0] && has_rd[0]);
            cp_full:           cover (f_nalloc == (FW+1)'(F_RE));
            cp_ckpt_pair1:     cover (adv && ckpt_save && ckpt_slot && alloc == 2'b11);
            cp_cdb_ready:      cover (adv && f_fire[0] && rdy1[0] &&
                                      f_owed(ps1[0], f_sh, f_cnt, f_hrd, f_wr, f_pd));
        end
    end
`endif

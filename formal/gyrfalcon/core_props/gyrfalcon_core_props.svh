// gyrfalcon_core_props.svh -- spliced into
// projects/components/riscv-ip/gyrfalcon-rv32ima/rtl/top/gyrfalcon_core.sv
// before endmodule by formal/gyrfalcon/core_props/Makefile (FLAT_SPLICE), so
// the properties see the core's internal nets while the RTL carries no
// assertions (Micro Architect rule).  riscv-ip/gyrfalcon-rv32ima TASK-003, PRD §5.
// Built for the harness's configuration (A_EXT = 1, CACHE_EN = 0).
//
// The unit proofs (rename_props, rob_props) take the core's side of the
// contract as given; the first group here is that side.  Precision,
// liveness and gyrfalcon-A are core properties.  yosys does not resolve a
// hierarchical name into a child (it becomes a free wire), so everything
// here reads the core's own nets and the units' ports, plus a ghost table
// per ROB index written at allocation: {pc, pd, has_rd, done}.
//
// Completions and CDB writes (what the unit proofs assume):
//   kp_cmp_live  -- a completion names a live ROB entry that is not done
//                   (no completion for a killed or retired instruction, none
//                   twice);
//   kp_cdb_*     -- each CDB write is to the destination of the instruction
//                   completing with it (ALU0 / ALU1 / M / load / CSR / A).
//                   A load's write in a flush cycle is not a completion (the
//                   LSU drops cb_valid, not cb_wen): its entry is live at the
//                   cycle's start and the flush frees the register, so the
//                   write is harmless, and the unit proofs allow a CDB write
//                   for any entry live at the start of the cycle;
//   kp_alu_own   -- an ALU's execute register holds a live instruction, and
//                   the instruction allocated at its ROB index (its pc): a
//                   station entry that survived a kill and was selected after
//                   its index was reallocated would carry the old pc (the
//                   stations are one module, gyrfalcon_rs, with the LS
//                   station's kill the ALU stations' kill);
//   kp_m_live, kp_md_live, kp_a_live -- the multiply register, the divider
//                   and the A op in flight hold live instructions.
// Precision (PRD §5: no committed state from an instruction younger than a
// trapping or mispredicted one):
//   pp_pc_chain  -- every retirement is at the PC the previous one left for
//                   (riscv-formal's pc_fwd): no wrong-path instruction and
//                   nothing after a trap retires, none twice, none skipped;
//   pp_store_*   -- every write the store buffer makes to memory is the
//                   oldest committed store not yet written, its address,
//                   strobes and data; none without one (a store younger than
//                   a trap or a mispredict never reaches memory).
// Bounded liveness (PRD §5):
// The file holds two property sets, split by the GF_DEEP define so each
// proof carries only its own cone: core_props (no define) checks the
// completion / CDB rules and precision; core_deep (--define=GF_DEEP) checks
// bounded liveness and the A reservation, which need a deeper bound.
//   lp_head      -- with an instruction at the ROB head, the core retires
//                   within LIVE_N advancing cycles (mem_wait free; held cycles
//                   are not counted).
// gyrfalcon-A (PRD §5, G20):
//   ap_sc_*      -- a committing SC succeeds (rd = 0, writes) exactly when
//                   the reservation model holds its word: set by a committed
//                   LR, cleared by any committed SC, any trap and mret; the
//                   word is the aligned word (granularity);
//   ap_a_write   -- the A unit writes only for the head A op: an AMO, or an
//                   SC that holds the reservation.

`ifdef FORMAL
    localparam int F_RE   = ROB_ENTRIES;
    // The head's retire bound in advancing cycles.  Measured, not chosen:
    // covers reach head stalls of 4..9 (9 first at step 20) and none of 10
    // or 11 within 24 steps, so 10 is the tight bound at the proof's depth.
    localparam int LIVE_N = 10;
    localparam int F_QD   = 4;          // committed-store queue (>= SB_ENTRIES)
    localparam int F_QW   = $clog2(F_QD);

    function automatic logic f_live(input logic [RW-1:0] i, input logic [RW-1:0] head,
                                    input logic [RW:0] free);
        logic [RW-1:0] d;
        logic [RW:0]   n;
        d = i - head;
        n = (RW+1)'(F_RE) - free;
        return {1'b0, d} < n;
    endfunction

    // ---- Ghost table, per ROB index ----------------------------------------
    logic [F_RE-1:0][31:0]   f_pc;
    logic [F_RE-1:0][PW-1:0] f_pd;
    logic [F_RE-1:0]         f_hrd, f_done;

    always_ff @(posedge clk) begin
        if (!w_aresetn) begin
            f_done <= '0;
        end else if (adv) begin
            for (int c = 0; c < 3; c++)
                if (cmp_valid[c]) f_done[cmp_idx[c]] <= 1'b1;
            if (!w_flush) begin
                for (int k = 0; k < 2; k++) begin
                    if (w_fire[k]) begin
                        f_pc  [rob_alloc_idx[k]] <= r_fb_pc[k];
                        f_pd  [rob_alloc_idx[k]] <= w_alloc_pd[k];
                        f_hrd [rob_alloc_idx[k]] <= d_has_rd[k];
                        f_done[rob_alloc_idx[k]] <= w_alloc_done[k];
                    end
                end
            end
        end
    end

`ifndef GF_DEEP
    // ---- Completions and CDB writes -----------------------------------------
    // Generate-scope names read once here: yosys resolves them relative to a
    // labelled assert's own scope otherwise.
    logic [1:0]          f_xv;
    logic [1:0][RW-1:0]  f_xrob;
    logic [1:0][31:0]    f_xpc;
    logic [RW-1:0]       f_arob;
    assign f_xv[0]   = g_alu[0].r_x_valid;
    assign f_xv[1]   = g_alu[1].r_x_valid;
    assign f_xrob[0] = g_alu[0].r_x_rob;
    assign f_xrob[1] = g_alu[1].r_x_rob;
    assign f_xpc[0]  = g_alu[0].r_x_pay.pc;
    assign f_xpc[1]  = g_alu[1].r_x_pay.pc;
    // The A op in flight's ROB index, recorded at its dispatch (g_amo exists
    // only when A_EXT, so its own register cannot be named here).
    always_ff @(posedge clk) begin
        if (adv && ((w_fire[0] && d_a[0]) || (w_fire[1] && d_a[1])))
            f_arob <= rob_alloc_idx[!(w_fire[0] && d_a[0])];
    end

    always @* begin
        if (w_aresetn && adv) begin
            for (int c = 0; c < 3; c++) begin
                if (cmp_valid[c]) begin
                    kp_cmp_live: assert (f_live(cmp_idx[c], rob_head_idx, rob_free) &&
                                         !f_done[cmp_idx[c]]);
                end
            end
            // Separate ifs, never an else chain: sv2v folds an else around a
            // labelled assert into the assert's action block (handbook,
            // formal.md, peregrine's traps).
            if (cdb_v[0] && c_csr_wb)
                kp_cdb_csr: assert (cdb_tag[0] == f_pd[rob_head_idx] && f_hrd[rob_head_idx]);
            if (cdb_v[0] && !c_csr_wb && m_out_v)
                kp_cdb_m:   assert (cdb_tag[0] == f_pd[m_rob] && f_hrd[m_rob]);
            if (cdb_v[0] && !c_csr_wb && !m_out_v)
                kp_cdb_a0:  assert (cdb_tag[0] == f_pd[f_xrob[0]] && f_hrd[f_xrob[0]]);
            if (cdb_v[1] && c_amo_wb)
                kp_cdb_amo: assert (cdb_tag[1] == f_pd[rob_head_idx] && f_hrd[rob_head_idx]);
            if (cdb_v[1] && !c_amo_wb && cb_wen)
                kp_cdb_ld:  assert (cdb_tag[1] == f_pd[cb_rob] && f_hrd[cb_rob] &&
                                     f_live(cb_rob, rob_head_idx, rob_free) && (cb_valid || w_flush));
            if (cdb_v[1] && !c_amo_wb && !cb_wen)
                kp_cdb_a1:  assert (cdb_tag[1] == f_pd[f_xrob[1]] && f_hrd[f_xrob[1]]);
        end
    end

    always @* begin
        if (w_aresetn) begin
            if (f_xv[0])
                kp_alu_own0: assert (f_live(f_xrob[0], rob_head_idx, rob_free) && (f_xpc[0] == f_pc[f_xrob[0]]));
            if (f_xv[1])
                kp_alu_own1: assert (f_live(f_xrob[1], rob_head_idx, rob_free) && (f_xpc[1] == f_pc[f_xrob[1]]));
            if (r_m2_valid) kp_m_live:  assert (f_live(r_m2_rob, rob_head_idx, rob_free));
            if (!mdu_idle)  kp_md_live: assert (f_live(r_md_rob, rob_head_idx, rob_free));
            if (am_inflight) kp_a_live: assert (f_live(f_arob, rob_head_idx, rob_free));
        end
    end

    // ---- Precision: the retired PC chain --------------------------------------
    logic        f_npc_v;
    logic [31:0] f_npc;
    always_ff @(posedge clk) begin
        if (!w_aresetn) begin
            f_npc_v <= 1'b0;
        end else if (rvfi_valid[0]) begin
            f_npc_v <= 1'b1;
            f_npc   <= rvfi_valid[1] ? rvfi_pc_wdata[1] : rvfi_pc_wdata[0];
        end
    end
    always @* begin
        if (w_aresetn) begin
            if (rvfi_valid[0] && f_npc_v) pp_pc_chain0: assert (rvfi_pc_rdata[0] == f_npc);
            if (rvfi_valid[1]) begin
                pp_pc_pair:   assert (rvfi_valid[0]);
                pp_pc_chain1: assert (rvfi_pc_rdata[1] == rvfi_pc_wdata[0]);
                pp_pc_notrap: assert (!rvfi_trap[0] && !rvfi_trap[1]);
            end
        end
    end

    // ---- Precision: committed stores reach memory, in order -------------------
    logic [F_QD-1:0][29:0] f_q_addr;
    logic [F_QD-1:0][3:0]  f_q_strb;
    logic [F_QD-1:0][31:0] f_q_data;
    logic [F_QW:0]         f_q_head, f_q_tail;
    logic [F_QW:0]         f_q_n;
    assign f_q_n = f_q_tail - f_q_head;

    logic       f_lsu_wr;
    logic [1:0] f_st_cm;            // slot commits a store
    assign f_lsu_wr = dmem_req && (dmem_wstrb != 4'b0000) && !am_req_v;
    assign f_st_cm  = {c1_commit && hx_is_store[1], c_commit && h_is_store && !h_amo};

    function automatic logic [31:0] f_bm(input logic [3:0] s);
        return {{8{s[3]}}, {8{s[2]}}, {8{s[1]}}, {8{s[0]}}};
    endfunction

    always_ff @(posedge clk) begin
        if (!w_aresetn) begin
            f_q_head <= '0;
            f_q_tail <= '0;
        end else if (adv) begin
            if (f_lsu_wr) f_q_head <= f_q_head + 1'b1;
            begin
                logic [F_QW:0] t;
                t = f_q_tail;
                for (int k = 0; k < 2; k++) begin
                    if (f_st_cm[k]) begin
                        f_q_addr[t[F_QW-1:0]] <= rvfi_mem_addr[k][31:2];
                        f_q_strb[t[F_QW-1:0]] <= rvfi_mem_wmask[k];
                        f_q_data[t[F_QW-1:0]] <= rvfi_mem_wdata[k];
                        t = t + 1'b1;
                    end
                end
                f_q_tail <= t;
            end
        end
    end

    always @* begin
        if (w_aresetn) begin
            pp_store_bound: assert (f_q_n <= (F_QW+1)'(SB_ENTRIES));
            if (f_lsu_wr) begin
                pp_store_owed: assert (f_q_n != '0);
                pp_store_addr: assert (dmem_addr[31:2] == f_q_addr[f_q_head[F_QW-1:0]]);
                pp_store_strb: assert (dmem_wstrb == f_q_strb[f_q_head[F_QW-1:0]]);
                pp_store_data: assert ((dmem_wdata & f_bm(dmem_wstrb)) ==
                                       (f_q_data[f_q_head[F_QW-1:0]] & f_bm(dmem_wstrb)));
            end
        end
    end

`endif

`ifdef GF_DEEP
    // ---- Bounded liveness ---------------------------------------------------------
    logic [4:0] f_stall;
    always_ff @(posedge clk) begin
        if (!w_aresetn)  f_stall <= '0;
        else if (adv)    f_stall <= (h_valid && !c_retire) ? f_stall + 1'b1 : '0;
    end
    always @* begin
        if (w_aresetn) lp_head: assert (f_stall < 5'(LIVE_N));
    end

    // ---- gyrfalcon-A: the reservation ---------------------------------------------
    logic        f_rv;
    logic [29:0] f_rw;
    logic [4:0]  f_f5;
    logic        f_is_lr, f_is_sc, f_sc_ok;
    assign f_f5    = h_insn[31:27];
    assign f_is_lr = h_amo && (f_f5 == 5'b00010);
    assign f_is_sc = h_amo && (f_f5 == 5'b00011);
    assign f_sc_ok = f_rv && (f_rw == am_addr[31:2]);

    always_ff @(posedge clk) begin
        if (!w_aresetn) begin
            f_rv <= 1'b0;
        end else if (adv) begin
            if (c_trap || c_mret)          f_rv <= 1'b0;
            else if (c_amo_go && f_is_sc)  f_rv <= 1'b0;
            else if (c_amo_go && f_is_lr) begin
                f_rv <= 1'b1;
                f_rw <= am_addr[31:2];
            end
        end
    end

    always @* begin
        if (w_aresetn) begin
            if (c_amo_go && f_is_sc) begin
                ap_sc_rd:    assert (am_rd == (f_sc_ok ? 32'd0 : 32'd1));
                ap_sc_wrote: assert (am_wrote == f_sc_ok);
            end
            if (dmem_req && am_req_v && (dmem_wstrb != 4'b0000)) begin
                ap_a_write:  assert (h_amo && (!f_is_sc || f_sc_ok) && !f_is_lr);
            end
        end
    end

`endif

    // ---- Covers -----------------------------------------------------------------------
    always @* begin
        if (w_aresetn) begin
            cp_retire2:     cover (rvfi_valid == 2'b11);
            cp_restore:     cover (adv && w_rs_v);
            cp_mispredict:  cover (rvfi_valid[0] && rvfi_bp_mispredict[0]);
            cp_irq:         cover (rvfi_valid[0] && rvfi_trap[0] && rvfi_trap_cause[0][31]);
            cp_load_wb:     cover (adv && cb_wen);
`ifndef GF_DEEP
            cp_store_drain: cover (f_lsu_wr);
            cp_alu_after_restore: cover (adv && w_rs_v && f_xv[0] && f_xv[1]);
`else
            cp_sc_ok:       cover (adv && c_amo_go && f_is_sc && f_sc_ok);
            cp_sc_fail:     cover (adv && c_amo_go && f_is_sc && !f_sc_ok);
            cp_sc_trap:     cover (adv && c_trap && f_rv);
            cp_amo_write:   cover (dmem_req && am_req_v && (dmem_wstrb != 4'b0000) && !f_is_sc);
            // a stall one short of the bound: the bound is not slack
            cp_stall_max:   cover (f_stall == 5'(LIVE_N - 1));
`endif
        end
    end
`endif

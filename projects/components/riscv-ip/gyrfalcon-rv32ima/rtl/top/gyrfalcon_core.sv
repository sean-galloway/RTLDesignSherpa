// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: gyrfalcon_core
// Purpose: gyrfalcon, the falcon-suite rung-4 core: an in-order front end,
//          out-of-order execution over renamed registers, and in-order
//          commit from a reorder buffer (PRD §4.1).
//
//          riscv-ip/gyrfalcon-rv32ima TASK-001 stage 1 (PRD §7): the scalar
//          out-of-order core.  DISPATCH_W = COMMIT_W = 1, no caches
//          (CACHE_EN = 0), no predictor (predict not taken), FLUSH_RESTART
//          recovery; ALU0, ALU1, the LSU with its store buffer, traps and
//          the CSRs.  Stage 2 adds the M unit (M_EXT = 1): M ops issue
//          from ALU1's station into a pipelined multiplier (MUL_DSP = 1)
//          or the iterative divider rv32_mdu, and independent work keeps
//          issuing past a busy divide (G11).
//
//          The machine, front to back:
//          - Fetch.  r_pc addresses the instruction memory (combinational
//            read, the cacheless contract); the word lands in the fetch
//            register r_f_*.  Sequential fetch, plus one redirect at
//            dispatch: a JAL's target is known there (G13), so dispatching
//            a JAL whose target is aligned refetches from the target and
//            drops the fall-through word fetched behind it.
//          - Decode / rename / dispatch, one stage from the fetch register:
//            rv32i_decode and rv32i_imm_gen, the map-table read, a free-
//            list pop for an rd other than x0, the ROB entry, and the
//            station entry (ALU0 or ALU1 by free space, or LS; a store also
//            takes its store-buffer entry).  Dispatch stalls on a full ROB,
//            station or store buffer.  A source the instruction does not
//            use renames to p0 (always ready, reads zero), so LUI's operand
//            a is zero without a special case.
//          - Instructions that need no execute unit complete at dispatch: a
//            decode exception (illegal, ecall, ebreak) and fence.
//          - Serializing instructions (G17): CSR ops, mret, ecall, ebreak
//            and fence.i dispatch only into an empty ROB and block dispatch
//            behind them until they leave the head.  The CSR op, mret and
//            fence.i then execute at the head (the CSR unit below), with no
//            station: everything older has committed, so the CSR file and
//            the PRF hold the architectural state they read.
//          - Issue: each station selects its oldest ready entry, operands
//            from the PRF or bypassed from this cycle's CDBs, into the
//            unit's execute register.  ALU ops take one execute cycle; a
//            dependent ALU op issues the cycle after its producer
//            (wakeup on the producer's CDB broadcast, data bypassed).
//          - CDB0 = ALU0, the M unit (or the head CSR unit's rd write);
//            CDB1 = ALU1 or the LSU's load writeback, the LSU first: ALU1
//            does not select an ALU op in a cycle the LSU has a load in its
//            address stage (G11).
//          - The M unit (stage 2).  An M op is steered to ALU1's station
//            and selected into ALU1's execute register like an ALU op;
//            from there a multiply (MUL_DSP = 1) enters the two-cycle
//            pipelined multiplier (one product register, a new multiply
//            every cycle) and a divide (or any M op at MUL_DSP = 0) starts
//            rv32_mdu, non-pipelined with a busy bit: a station entry
//            for it is eligible only while the unit is free.  M results
//            take CDB0 and completion port 0 ahead of ALU0 (the multiplier
//            first, then the divider's held result); ALU0's execute
//            register holds for the cycle and its station does not select.
//            Loads keep CDB1 to themselves and ALU1.  A flush cancels the
//            divider and empties the multiplier (FLUSH_RESTART).
//          - Commit, one a cycle at the head: an interrupt (pending and
//            enabled) is taken on the head instruction instead of it; a
//            done entry with an exception traps; a done entry commits (a
//            store marks its buffer entry committed; fence and fence.i
//            wait first until every committed store has drained).  A trap, an mret,
//            a fence.i and a committed mispredict (a branch or JALR whose
//            next PC is not the fall-through) flush: ROB, stations, units
//            and the uncommitted store-buffer entries are emptied, the
//            speculative map takes the committed map, and fetch restarts
//            (FLUSH_RESTART, G8).  Precise by construction: nothing writes
//            the committed map, the CSR file or memory before its
//            instruction is at the head.
//          - mem_wait holds every register in the core for the cycle
//            (adv = 0), as in peregrine's cacheless contract.
//
// Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
// Subsystem: riscv-ip/gyrfalcon-rv32ima
//
// Author: sean galloway
// Created: 2026-11-29
//
// Parameters:
//   - RESET_ADDR: first fetch address.
//   - DISPATCH_W, COMMIT_W: 1 (stage 1; 2 arrives with stage 3, G10).
//   - NUM_PREGS, ROB_ENTRIES: 64 and 32 (G3, G4; NUM_PREGS = 32 +
//     ROB_ENTRIES is checked by gyrfalcon_rename).
//   - RS_ALU_ENTRIES, RS_LS_ENTRIES: 4 and 6 (G11).
//   - SB_ENTRIES: 8 (G14).
//   - RECOVERY_MODE: FLUSH_RESTART only in stage 1 (CKPT_RESTORE is stage 4).
//   - M_EXT: 1 builds the M unit (stage 2); 0 leaves the M encodings
//     illegal.
//   - MUL_DSP: 1 (default) multiplies in the pipelined two-cycle multiplier
//     (a DSP product on the FPGA; owner 2026-11-29, best performance);
//     0 multiplies iteratively in rv32_mdu beside the divide.
//   - BP_EN, CACHE_EN: 0 in stage 1.

`timescale 1ns / 1ps

`include "reset_defs.svh"

module gyrfalcon_core #(
    parameter logic [31:0] RESET_ADDR     = 32'h0000_0000,
    parameter int          DISPATCH_W     = 1,
    parameter int          COMMIT_W       = 1,
    parameter int          NUM_PREGS      = 64,
    parameter int          ROB_ENTRIES    = 32,
    parameter int          RS_ALU_ENTRIES = 4,
    parameter int          RS_LS_ENTRIES  = 6,
    parameter int          SB_ENTRIES     = 8,
    parameter int          RECOVERY_MODE  = 0,
    parameter bit          M_EXT          = 1'b1,
    parameter bit          MUL_DSP        = 1'b1,
    parameter bit          BP_EN          = 1'b0,
    parameter bit          CACHE_EN       = 1'b0
) (
    input  logic        clk,
    input  logic        rst_n,
    input  logic        mem_wait,
    output logic [31:0] imem_addr,
    input  logic [31:0] imem_rdata,
    output logic        dmem_req,
    output logic [31:0] dmem_addr,
    input  logic [31:0] dmem_rdata,
    output logic [3:0]  dmem_wstrb,
    output logic [31:0] dmem_wdata,
    input  logic        irq_software,
    input  logic        irq_timer,
    input  logic        irq_external,
    output logic        rvfi_valid,
    output logic [63:0] rvfi_order,
    output logic [31:0] rvfi_pc_rdata,
    output logic [31:0] rvfi_pc_wdata,
    output logic [31:0] rvfi_insn,
    output logic        rvfi_trap,
    output logic [4:0]  rvfi_rs1_addr,
    output logic [4:0]  rvfi_rs2_addr,
    output logic [31:0] rvfi_rs1_rdata,
    output logic [31:0] rvfi_rs2_rdata,
    output logic [4:0]  rvfi_rd_addr,
    output logic [31:0] rvfi_rd_wdata,
    output logic [31:0] rvfi_mem_addr,
    output logic [3:0]  rvfi_mem_rmask,
    output logic [3:0]  rvfi_mem_wmask,
    output logic [31:0] rvfi_mem_rdata,
    output logic [31:0] rvfi_mem_wdata,
    output logic [31:0] rvfi_trap_cause,
    // Predictor observation (peregrine's RVFI extras; no predictor in
    // stage 1, so the guess is always not-taken).
    output logic        rvfi_bp_pred_taken,
    output logic [31:0] rvfi_bp_pred_target,
    output logic        rvfi_bp_mispredict,
    // Out-of-order observation (G19): the retiring instruction's ROB index.
    output logic [$clog2(ROB_ENTRIES)-1:0] rvfi_rob_idx
);

    import rv32i_pkg::*;
    import rv32_csr_pkg::*;
    import gyrfalcon_pkg::*;

    localparam int PW  = $clog2(NUM_PREGS);
    localparam int RW  = $clog2(ROB_ENTRIES);
    localparam int SW  = $clog2(SB_ENTRIES);
    localparam int AEW = (RS_ALU_ENTRIES > 1) ? $clog2(RS_ALU_ENTRIES) : 1;
    localparam int LEW = (RS_LS_ENTRIES > 1) ? $clog2(RS_LS_ENTRIES) : 1;

    localparam logic [6:0] OPC_OP     = 7'b0110011;
    localparam logic [6:0] OPC_OP_IMM = 7'b0010011;
    localparam logic [6:0] OPC_LOAD   = 7'b0000011;
    localparam logic [6:0] OPC_STORE  = 7'b0100011;
    localparam logic [6:0] OPC_BRANCH = 7'b1100011;
    localparam logic [6:0] OPC_JALR   = 7'b1100111;
    localparam logic [6:0] OPC_SYSTEM = 7'b1110011;
    localparam logic [6:0] OPC_FENCE  = 7'b0001111;

    localparam logic [1:0] CSR_RW = 2'b01;
    localparam logic [1:0] CSR_RS = 2'b10;
    localparam logic [1:0] CSR_RC = 2'b11;

    initial begin
        if (DISPATCH_W != 1 || COMMIT_W != 1)
            $error("gyrfalcon_core: stage 2 builds DISPATCH_W = COMMIT_W = 1 only");
        if (RECOVERY_MODE != FLUSH_RESTART)
            $error("gyrfalcon_core: stage 2 builds RECOVERY_MODE = FLUSH_RESTART only");
        if (BP_EN || CACHE_EN)
            $error("gyrfalcon_core: BP_EN and CACHE_EN arrive in stages 4 and 5");
    end

    // Boundary reset synchronization.
    logic w_aresetn;
    reset_sync #(
        .N             (3),
        .KEEP_ATTRS    (1'b1),
        .IN_ACTIVE_LOW (1'b1),
        .OUT_ACTIVE_LOW(1'b1),
        .ASYNC_ASSERT  (1'b1)
    ) u_reset_sync (
        .clk        (clk),
        .rst_n      (rst_n),
        .sync_rst_n (w_aresetn)
    );

    logic adv;
    assign adv = ~mem_wait;

    // Commit-side redirect (declared early for fetch).
    logic        w_flush;
    logic [31:0] w_redirect_pc;

    // =================================================================
    // Fetch
    // =================================================================
    logic [31:0] r_pc;
    logic        r_f_valid;
    logic [31:0] r_f_pc;
    logic [31:0] r_f_insn;

    logic        w_dsp_fire;     // the fetch register dispatches this cycle
    logic        w_jal_redirect; // ... and it is a JAL with an aligned target
    logic [31:0] w_jal_target;

    assign imem_addr = r_pc;

    `ALWAYS_FF_RST(clk, w_aresetn,
        if (`RST_ASSERTED(w_aresetn)) begin
            r_pc      <= RESET_ADDR;
            r_f_valid <= 1'b0;
        end else if (adv) begin
            if (w_flush) begin
                r_pc      <= w_redirect_pc;
                r_f_valid <= 1'b0;
            end else if (w_jal_redirect) begin
                r_pc      <= w_jal_target;
                r_f_valid <= 1'b0;
            end else if (w_dsp_fire || !r_f_valid) begin
                r_pc      <= r_pc + 32'd4;
                r_f_valid <= 1'b1;
            end
        end
    )

    always_ff @(posedge clk) begin
        if (adv && (w_dsp_fire || !r_f_valid)) begin
            r_f_pc   <= r_pc;
            r_f_insn <= imem_rdata;
        end
    end

    // =================================================================
    // Decode
    // =================================================================
    alu_op_e     d_alu_op;
    imm_sel_e    d_imm_sel;
    logic        d_src_a_pc, d_src_b_imm, d_rd_wen, d_mem, d_we;
    logic [1:0]  d_size;
    logic        d_branch, d_jump, d_jalr;
    logic [3:0]  d_halt;
    logic        d_csr, d_mret, d_m;
    logic [31:0] d_imm;

    rv32i_decode #(
        .M_EXT (M_EXT),
        .ZICSR (1'b1)
    ) u_decode (
        .insn          (r_f_insn),
        .alu_op        (d_alu_op),
        .imm_sel       (d_imm_sel),
        .alu_src_a_pc  (d_src_a_pc),
        .alu_src_b_imm (d_src_b_imm),
        .rd_wen        (d_rd_wen),
        .dmem_req      (d_mem),
        .dmem_we       (d_we),
        .dmem_size     (d_size),
        .branch        (d_branch),
        .jump          (d_jump),
        .jalr          (d_jalr),
        .halt_cause    (d_halt),
        .csr_stub      (),
        .m_op          (d_m),
        .csr_op        (d_csr),
        .mret          (d_mret)
    );

    rv32i_imm_gen u_imm_gen (
        .insn (r_f_insn),
        .imm  (d_imm)
    );

    logic [6:0] d_opc;
    logic [2:0] d_f3;
    logic [4:0] d_rs1, d_rs2, d_rd;
    logic       d_exc, d_fence, d_fencei, d_ecall_brk, d_serial;
    logic       d_uses1, d_uses2, d_has_rd, d_to_alu;
    ser_e       d_ser;

    assign d_opc  = r_f_insn[6:0];
    assign d_f3   = r_f_insn[14:12];
    assign d_rs1  = r_f_insn[19:15];
    assign d_rs2  = r_f_insn[24:20];
    assign d_rd   = r_f_insn[11:7];
    assign d_exc  = (d_halt != EXC_NONE);
    assign d_fence  = (d_opc == OPC_FENCE) && (d_f3 == 3'b000) && !d_exc;
    assign d_fencei = (d_opc == OPC_FENCE) && (d_f3 == 3'b001) && !d_exc;
    assign d_ecall_brk = (d_halt == EXC_ECALL) || (d_halt == EXC_EBREAK);
    assign d_ser    = d_csr ? SER_CSR : d_mret ? SER_MRET : d_fencei ? SER_FENCEI : SER_NONE;
    assign d_serial = (d_ser != SER_NONE) || d_ecall_brk;
    assign d_uses1  = (d_opc == OPC_OP) || (d_opc == OPC_OP_IMM) || (d_opc == OPC_LOAD) ||
                      (d_opc == OPC_STORE) || (d_opc == OPC_BRANCH) || (d_opc == OPC_JALR) ||
                      (d_csr && !d_f3[2]);
    assign d_uses2  = (d_opc == OPC_OP) || (d_opc == OPC_STORE) || (d_opc == OPC_BRANCH);
    assign d_has_rd = d_rd_wen && (d_rd != 5'd0) && !d_exc;
    assign d_to_alu = !d_exc && !d_serial && !d_mem && !d_fence;

    assign w_jal_target = r_f_pc + d_imm;

    // =================================================================
    // Rename, ROB, stations, LSU (declarations)
    // =================================================================
    logic [1:0]          cdb_v;
    logic [1:0][PW-1:0]  cdb_tag;
    logic [1:0][31:0]    cdb_data;

    logic [PW-1:0] rn_ps1, rn_ps2, rn_pd_new, rn_pd_old;
    logic          rn_rdy1, rn_rdy2, rn_free_empty;

    logic          rob_full, rob_empty;
    logic [RW-1:0] rob_alloc_idx, rob_head_idx;

    // Head view
    logic          h_valid, h_done, h_mispredict, h_is_load, h_is_store, h_fence;
    logic [31:0]   h_pc, h_insn, h_next_pc, h_mem_addr, h_mem_rdata, h_rs1, h_rs2;
    logic [3:0]    h_exc;
    logic [4:0]    h_rd;
    logic [PW-1:0] h_pd, h_pd_old, h_ps1;
    ser_e          h_ser;

    // Commit decisions
    logic        c_retire, c_commit, c_trap;
    logic [31:0] c_trap_cause, c_trap_tval;

    // =================================================================
    // Dispatch
    // =================================================================
    typedef struct packed {
        logic [31:0] pc;
        logic [31:0] imm;
        alu_op_e     alu_op;
        logic        src_a_pc;
        logic        src_b_imm;
        logic        branch;
        logic        jump;
        logic        jalr;
        logic [2:0]  funct3;
        logic        m_op;
        logic        has_rd;
        logic [PW-1:0] pd;
    } alu_pay_t;

    typedef struct packed {
        logic [31:0] imm;
        logic [2:0]  funct3;
        logic        store;
        logic [SW:0] sq;
        logic        has_rd;
        logic [PW-1:0] pd;
    } ls_pay_t;

    localparam int ALU_PAY_W = $bits(alu_pay_t);
    localparam int LS_PAY_W  = $bits(ls_pay_t);

    logic          alu0_full, alu1_full, ls_full;
    logic [AEW:0]  alu0_free, alu1_free;
    logic          sq_full, sq_empty, sq_drained;
    logic [SW:0]   sq_tail;
    logic          r_ser_busy;

    logic w_dsp_stall, w_to_alu0, w_to_alu1;

    // M ops go to ALU1's station only (the M unit sits behind it).
    assign w_to_alu0 = d_to_alu && !d_m && !alu0_full &&
                       (alu1_full || (alu0_free >= alu1_free));
    assign w_to_alu1 = d_to_alu && !w_to_alu0 && !alu1_full;

    assign w_dsp_stall = rob_full ||
                         (d_has_rd && rn_free_empty) ||
                         (d_to_alu && !d_m && alu0_full && alu1_full) ||
                         (d_m && alu1_full) ||
                         (d_mem && ls_full) ||
                         (d_mem && d_we && sq_full) ||
                         (d_serial && !rob_empty) ||
                         r_ser_busy;
    assign w_dsp_fire     = r_f_valid && !w_dsp_stall && !w_flush;
    assign w_jal_redirect = w_dsp_fire && d_jump && !d_exc && (w_jal_target[1:0] == 2'b00);

    logic [PW-1:0] w_dsp_ps1, w_dsp_ps2;
    logic          w_dsp_rdy1, w_dsp_rdy2;
    assign w_dsp_ps1  = d_uses1 ? rn_ps1 : '0;
    assign w_dsp_ps2  = d_uses2 ? rn_ps2 : '0;
    assign w_dsp_rdy1 = !d_uses1 || rn_rdy1;
    assign w_dsp_rdy2 = !d_uses2 || rn_rdy2;

    alu_pay_t w_alu_pay;
    ls_pay_t  w_ls_pay;
    assign w_alu_pay = '{pc: r_f_pc, imm: d_imm, alu_op: d_alu_op, src_a_pc: d_src_a_pc,
                         src_b_imm: d_src_b_imm, branch: d_branch, jump: d_jump,
                         jalr: d_jalr, funct3: d_f3, m_op: d_m, has_rd: d_has_rd,
                         pd: rn_pd_new};
    assign w_ls_pay  = '{imm: d_imm, funct3: d_f3, store: d_we, sq: sq_tail,
                         has_rd: d_has_rd, pd: rn_pd_new};

    `ALWAYS_FF_RST(clk, w_aresetn,
        if (`RST_ASSERTED(w_aresetn)) begin
            r_ser_busy <= 1'b0;
        end else if (adv) begin
            if (w_flush || c_retire) r_ser_busy <= 1'b0;
            if (w_dsp_fire && d_serial) r_ser_busy <= 1'b1;
        end
    )

    gyrfalcon_rename #(
        .NUM_PREGS   (NUM_PREGS),
        .ROB_ENTRIES (ROB_ENTRIES)
    ) u_rename (
        .clk           (clk),
        .rst_n         (w_aresetn),
        .adv           (adv),
        .flush         (w_flush),
        .rs1           (d_rs1),
        .rs2           (d_rs2),
        .rd            (d_rd),
        .ps1           (rn_ps1),
        .ps2           (rn_ps2),
        .rdy1          (rn_rdy1),
        .rdy2          (rn_rdy2),
        .pd_new        (rn_pd_new),
        .pd_old        (rn_pd_old),
        .free_empty    (rn_free_empty),
        .alloc         (w_dsp_fire && d_has_rd),
        .cdb_valid     (cdb_v),
        .cdb_tag       (cdb_tag),
        .commit_alloc  (c_commit && (h_rd != 5'd0)),
        .commit_rd     (h_rd),
        .commit_pd     (h_pd),
        .commit_pd_old (h_pd_old)
    );

    // =================================================================
    // Execute: ALU0 / ALU1 registers, the LSU (completion wiring)
    // =================================================================
    logic [2:0]            cmp_valid;
    logic [2:0][RW-1:0]    cmp_idx;
    logic [2:0][3:0]       cmp_exc;
    logic [2:0]            cmp_set_npc;
    logic [2:0][31:0]      cmp_next_pc;
    logic [2:0]            cmp_mispredict;
    logic [2:0][31:0]      cmp_mem_addr;
    logic [2:0][31:0]      cmp_mem_rdata;
    logic [2:0][31:0]      cmp_rs1;
    logic [2:0][31:0]      cmp_rs2;

    gyrfalcon_rob #(
        .ROB_ENTRIES (ROB_ENTRIES),
        .PW          (PW)
    ) u_rob (
        .clk             (clk),
        .rst_n           (w_aresetn),
        .adv             (adv),
        .flush           (w_flush),
        .alloc           (w_dsp_fire),
        .alloc_pc        (r_f_pc),
        .alloc_insn      (r_f_insn),
        .alloc_next_pc   (w_jal_redirect ? w_jal_target : r_f_pc + 32'd4),
        .alloc_done      (d_exc || d_fence),
        .alloc_exc       (d_halt),
        .alloc_rd        (d_has_rd ? d_rd : 5'd0),
        .alloc_pd        (d_has_rd ? rn_pd_new : '0),
        .alloc_pd_old    (rn_pd_old),
        .alloc_ps1       (w_dsp_ps1),
        .alloc_is_load   (d_mem && !d_we && !d_exc),
        .alloc_is_store  (d_mem && d_we && !d_exc),
        .alloc_fence     (d_fence),
        .alloc_ser       (d_ser),
        .alloc_idx       (rob_alloc_idx),
        .full            (rob_full),
        .empty           (rob_empty),
        .head_idx        (rob_head_idx),
        .cmp_valid       (cmp_valid),
        .cmp_idx         (cmp_idx),
        .cmp_exc         (cmp_exc),
        .cmp_set_npc     (cmp_set_npc),
        .cmp_next_pc     (cmp_next_pc),
        .cmp_mispredict  (cmp_mispredict),
        .cmp_mem_addr    (cmp_mem_addr),
        .cmp_mem_rdata   (cmp_mem_rdata),
        .cmp_rs1         (cmp_rs1),
        .cmp_rs2         (cmp_rs2),
        .head_valid      (h_valid),
        .head_done       (h_done),
        .head_pc         (h_pc),
        .head_insn       (h_insn),
        .head_next_pc    (h_next_pc),
        .head_mispredict (h_mispredict),
        .head_exc        (h_exc),
        .head_rd         (h_rd),
        .head_pd         (h_pd),
        .head_pd_old     (h_pd_old),
        .head_ps1        (h_ps1),
        .head_is_load    (h_is_load),
        .head_is_store   (h_is_store),
        .head_fence      (h_fence),
        .head_ser        (h_ser),
        .head_mem_addr   (h_mem_addr),
        .head_mem_rdata  (h_mem_rdata),
        .head_rs1        (h_rs1),
        .head_rs2        (h_rs2),
        .retire          (c_retire)
    );

    // ---- PRF read ports -------------------------------------------------
    // 0/1 ALU0 src1/src2, 2/3 ALU1, 4/5 LS, 6 the head's rd (RVFI), 7 the
    // head CSR op's rs1.
    localparam int NR = 8;
    logic [NR-1:0][PW-1:0] prf_raddr;
    logic [NR-1:0][31:0]   prf_rdata;

    gyrfalcon_prf #(
        .NUM_PREGS (NUM_PREGS),
        .NR        (NR)
    ) u_prf (
        .clk   (clk),
        .adv   (adv),
        .wen   (cdb_v),
        .waddr (cdb_tag),
        .wdata (cdb_data),
        .raddr (prf_raddr),
        .rdata (prf_rdata)
    );

    // Operand value: the PRF, or this cycle's CDB.
    function automatic logic [31:0] opnd(input logic [1:0] byp,
                                         input logic [31:0] prf,
                                         input logic [1:0][31:0] cdb);
        return byp[0] ? cdb[0] : byp[1] ? cdb[1] : prf;
    endfunction

    // ---- ALU stations and execute registers -----------------------------
    logic [1:0]                 as_sel_v;
    logic [1:0][AEW-1:0]        as_sel_idx;
    logic [1:0][PW-1:0]         as_sel_ps1, as_sel_ps2;
    logic [1:0][1:0]            as_sel_byp1, as_sel_byp2;
    logic [1:0][RW-1:0]         as_sel_rob;
    logic [1:0][ALU_PAY_W-1:0]  as_sel_pay;
    logic                       lsu_cdb1_claim;
    // M unit status, for ALU1's eligibility and ALU0's hold.
    logic                       mdu_idle;
    logic                       m_out_v;

    for (genvar u = 0; u < 2; u++) begin : g_alu
        logic          w_full;
        logic [AEW:0]  w_free;
        logic          w_hold;   // ALU0: an M result has CDB0 this cycle
        logic [RS_ALU_ENTRIES-1:0]                w_elig;
        logic [RS_ALU_ENTRIES-1:0][ALU_PAY_W-1:0] w_ent_pay;
        // Execute register
        logic          r_x_valid;
        alu_pay_t      r_x_pay;
        logic [RW-1:0] r_x_rob;
        logic [31:0]   r_x_rs1, r_x_rs2;

        gyrfalcon_rs #(
            .ENTRIES (RS_ALU_ENTRIES),
            .PW      (PW),
            .RW      (RW),
            .PAY_W   (ALU_PAY_W),
            .KEEP    (1'b0)
        ) u_rs (
            .clk           (clk),
            .rst_n         (w_aresetn),
            .adv           (adv),
            .flush         (w_flush),
            .ins_valid     (w_dsp_fire && ((u == 0) ? w_to_alu0 : w_to_alu1)),
            .ins_ps1       (w_dsp_ps1),
            .ins_ps2       (w_dsp_ps2),
            .ins_rdy1      (w_dsp_rdy1),
            .ins_rdy2      (w_dsp_rdy2),
            .ins_rob       (rob_alloc_idx),
            .ins_pay       (w_alu_pay),
            .full          (w_full),
            .free_count    (w_free),
            .cdb_valid     (cdb_v),
            .cdb_tag       (cdb_tag),
            .sel_en        (!w_hold),
            .elig          (w_elig),
            .rob_head      (rob_head_idx),
            .sel_valid     (as_sel_v[u]),
            .sel_idx       (as_sel_idx[u]),
            .sel_ps1       (as_sel_ps1[u]),
            .sel_ps2       (as_sel_ps2[u]),
            .sel_byp1      (as_sel_byp1[u]),
            .sel_byp2      (as_sel_byp2[u]),
            .sel_rob       (as_sel_rob[u]),
            .sel_pay       (as_sel_pay[u]),
            .dealloc_valid (1'b0),
            .dealloc_idx   ('0),
            .replay_valid  (1'b0),
            .replay_idx    ('0),
            .ent_valid     (),
            .ent_pay       (w_ent_pay)
        );

        // Eligibility.  ALU0: everything.  ALU1: an ALU op only while CDB1
        // is not claimed by a load (LSU first); a pipelined multiply
        // always; a divider op only while rv32_mdu is free (idle, and not
        // about to start from this execute register).
        logic w_mdu_free;
        assign w_mdu_free = mdu_idle &&
                            !(r_x_valid && r_x_pay.m_op && (!MUL_DSP || r_x_pay.funct3[2]));
        always_comb begin
            for (int e = 0; e < RS_ALU_ENTRIES; e++) begin
                alu_pay_t p;
                p = alu_pay_t'(w_ent_pay[e]);
                if (u == 0)                         w_elig[e] = 1'b1;
                else if (!p.m_op)                   w_elig[e] = !lsu_cdb1_claim;
                else if (MUL_DSP && !p.funct3[2])   w_elig[e] = 1'b1;
                else                                w_elig[e] = w_mdu_free;
            end
        end
        assign w_hold = (u == 0) && r_x_valid && m_out_v;

        assign prf_raddr[2*u]     = as_sel_ps1[u];
        assign prf_raddr[2*u + 1] = as_sel_ps2[u];

        `ALWAYS_FF_RST(clk, w_aresetn,
            if (`RST_ASSERTED(w_aresetn)) begin
                r_x_valid <= 1'b0;
            end else if (adv) begin
                if (w_flush)      r_x_valid <= 1'b0;
                else if (!w_hold) r_x_valid <= as_sel_v[u];
            end
        )

        always_ff @(posedge clk) begin
            if (adv && as_sel_v[u]) begin
                r_x_pay <= alu_pay_t'(as_sel_pay[u]);
                r_x_rob <= as_sel_rob[u];
                r_x_rs1 <= opnd(as_sel_byp1[u], prf_rdata[2*u],     cdb_data);
                r_x_rs2 <= opnd(as_sel_byp2[u], prf_rdata[2*u + 1], cdb_data);
            end
        end

        // ---- Execute ---------------------------------------------------
        logic [31:0] w_a, w_b, w_y, w_target, w_next_pc, w_result, w_pc4;
        logic        w_eq, w_lt, w_ltu, w_cond, w_taken, w_misalign;

        assign w_a = r_x_pay.src_a_pc  ? r_x_pay.pc  : r_x_rs1;
        assign w_b = r_x_pay.src_b_imm ? r_x_pay.imm : r_x_rs2;

        rv32i_alu u_alu (
            .op  (r_x_pay.alu_op),
            .a   (w_a),
            .b   (w_b),
            .y   (w_y),
            .eq  (),
            .lt  (),
            .ltu ()
        );

        assign w_eq  = (r_x_rs1 == r_x_rs2);
        assign w_lt  = ($signed(r_x_rs1) < $signed(r_x_rs2));
        assign w_ltu = (r_x_rs1 < r_x_rs2);
        always_comb begin
            unique case (r_x_pay.funct3)
                3'b000:  w_cond = w_eq;      // BEQ
                3'b001:  w_cond = !w_eq;     // BNE
                3'b100:  w_cond = w_lt;      // BLT
                3'b101:  w_cond = !w_lt;     // BGE
                3'b110:  w_cond = w_ltu;     // BLTU
                default: w_cond = !w_ltu;    // BGEU
            endcase
        end
        assign w_pc4      = r_x_pay.pc + 32'd4;
        assign w_taken    = (r_x_pay.branch && w_cond) || r_x_pay.jump || r_x_pay.jalr;
        assign w_target   = r_x_pay.jalr ? ((r_x_rs1 + r_x_pay.imm) & 32'hFFFF_FFFE)
                                            : (r_x_pay.pc + r_x_pay.imm);
        assign w_next_pc  = w_taken ? w_target : w_pc4;
        assign w_misalign = w_taken && w_target[1];
        assign w_result   = (r_x_pay.jump || r_x_pay.jalr) ? w_pc4 : w_y;

        // Exported for the CDB / completion muxes.
        logic [31:0] o_result, o_next_pc;
        logic        o_mis, o_mispredict, o_wen;
        assign o_result     = w_result;
        assign o_next_pc    = w_next_pc;
        assign o_mis        = w_misalign;
        // A JAL was redirected at dispatch (its ROB next PC is the target);
        // a misaligned JAL traps, so its next PC does not matter.
        assign o_mispredict = !r_x_pay.jump && (w_next_pc != w_pc4);
        assign o_wen        = r_x_valid && r_x_pay.has_rd && !r_x_pay.m_op && !w_hold;
    end

    assign alu0_full = g_alu[0].w_full;
    assign alu1_full = g_alu[1].w_full;
    assign alu0_free = g_alu[0].w_free;
    assign alu1_free = g_alu[1].w_free;

    // ---- The M unit (stage 2) ---------------------------------------------
    // ALU1's execute register holds the selected M op for one cycle: a
    // multiply (MUL_DSP) moves into the product register, a divide (or any
    // M op at MUL_DSP = 0) starts rv32_mdu.
    logic x1_m, x1_mul, x1_mdu;
    assign x1_m   = M_EXT && g_alu[1].r_x_valid && g_alu[1].r_x_pay.m_op;
    assign x1_mul = x1_m && MUL_DSP && !g_alu[1].r_x_pay.funct3[2];
    assign x1_mdu = x1_m && !x1_mul;

    // Pipelined multiplier: one registered 33 x 33 signed product.
    logic        w_mul_sa, w_mul_sb;
    logic [65:0] w_mul_prod;
    assign w_mul_sa   = (g_alu[1].r_x_pay.funct3[1:0] == 2'b01) ||
                        (g_alu[1].r_x_pay.funct3[1:0] == 2'b10);   // mulh, mulhsu
    assign w_mul_sb   = (g_alu[1].r_x_pay.funct3[1:0] == 2'b01);   // mulh
    `ifdef XILINX
        (* use_dsp = "yes" *)
    `endif
    logic [65:0] w_mul_prod_dsp;
    assign w_mul_prod_dsp = $signed({w_mul_sa & g_alu[1].r_x_rs1[31], g_alu[1].r_x_rs1}) *
                            $signed({w_mul_sb & g_alu[1].r_x_rs2[31], g_alu[1].r_x_rs2});
    assign w_mul_prod = w_mul_prod_dsp;

    logic          r_m2_valid, r_m2_hi, r_m2_has_rd;
    logic [63:0]   r_m2_prod;
    logic [PW-1:0] r_m2_pd;
    logic [RW-1:0] r_m2_rob;
    logic [31:0]   r_m2_rs1, r_m2_rs2;

    `ALWAYS_FF_RST(clk, w_aresetn,
        if (`RST_ASSERTED(w_aresetn)) r_m2_valid <= 1'b0;
        else if (adv)                 r_m2_valid <= x1_mul && !w_flush;
    )
    always_ff @(posedge clk) begin
        if (adv && x1_mul) begin
            r_m2_prod   <= w_mul_prod[63:0];
            r_m2_hi     <= (g_alu[1].r_x_pay.funct3[1:0] != 2'b00);
            r_m2_has_rd <= g_alu[1].r_x_pay.has_rd;
            r_m2_pd     <= g_alu[1].r_x_pay.pd;
            r_m2_rob    <= g_alu[1].r_x_rob;
            r_m2_rs1    <= g_alu[1].r_x_rs1;
            r_m2_rs2    <= g_alu[1].r_x_rs2;
        end
    end

    // Divider (and the iterative multiply at MUL_DSP = 0).
    logic          mdu_done, mdu_take;
    logic [31:0]   mdu_result;
    logic          r_md_has_rd;
    logic [PW-1:0] r_md_pd;
    logic [RW-1:0] r_md_rob;
    logic [31:0]   r_md_rs1, r_md_rs2;

    // The multiplier has CDB0 first; the divider's result waits in done.
    assign mdu_take = mdu_done && !r_m2_valid;

    rv32_mdu #(
        .MUL_DSP (1'b0)
    ) u_mdu (
        .clk     (clk),
        .rst_n   (w_aresetn),
        .start   (adv && x1_mdu && !w_flush),
        .cancel  (adv && w_flush),
        .consume (adv && mdu_take),
        .funct3  (g_alu[1].r_x_pay.funct3),
        .a       (g_alu[1].r_x_rs1),
        .b       (g_alu[1].r_x_rs2),
        .idle    (mdu_idle),
        .done    (mdu_done),
        .result  (mdu_result)
    );

    always_ff @(posedge clk) begin
        if (adv && x1_mdu) begin
            r_md_has_rd <= g_alu[1].r_x_pay.has_rd;
            r_md_pd     <= g_alu[1].r_x_pay.pd;
            r_md_rob    <= g_alu[1].r_x_rob;
            r_md_rs1    <= g_alu[1].r_x_rs1;
            r_md_rs2    <= g_alu[1].r_x_rs2;
        end
    end

    // The M result this cycle (multiplier first).
    logic          m_has_rd;
    logic [PW-1:0] m_pd;
    logic [RW-1:0] m_rob;
    logic [31:0]   m_data, m_rs1, m_rs2;
    assign m_out_v  = r_m2_valid || mdu_done;
    assign m_has_rd = r_m2_valid ? r_m2_has_rd : r_md_has_rd;
    assign m_pd     = r_m2_valid ? r_m2_pd     : r_md_pd;
    assign m_rob    = r_m2_valid ? r_m2_rob    : r_md_rob;
    assign m_data   = r_m2_valid ? (r_m2_hi ? r_m2_prod[63:32] : r_m2_prod[31:0])
                                 : mdu_result;
    assign m_rs1    = r_m2_valid ? r_m2_rs1 : r_md_rs1;
    assign m_rs2    = r_m2_valid ? r_m2_rs2 : r_md_rs2;

    // ---- LS station and the LSU ------------------------------------------
    logic                  ls_sel_v;
    logic [LEW-1:0]        ls_sel_idx;
    logic [PW-1:0]         ls_sel_ps1, ls_sel_ps2;
    logic [1:0]            ls_sel_byp1, ls_sel_byp2;
    logic [RW-1:0]         ls_sel_rob;
    logic [LS_PAY_W-1:0]   ls_sel_pay;
    ls_pay_t               ls_sel_p;
    logic [RS_LS_ENTRIES-1:0]                ls_ent_valid, ls_elig;
    logic [RS_LS_ENTRIES-1:0][LS_PAY_W-1:0]  ls_ent_pay;
    logic [RS_LS_ENTRIES-1:0]                ls_ent_store;
    logic [RS_LS_ENTRIES-1:0][SW:0]          ls_ent_sq;
    logic                  ls_dealloc_v, ls_replay_v;
    logic [LEW-1:0]        ls_dealloc_idx, ls_replay_idx;

    always_comb begin
        for (int e = 0; e < RS_LS_ENTRIES; e++) begin
            ls_pay_t p;
            p = ls_pay_t'(ls_ent_pay[e]);
            ls_ent_store[e] = p.store;
            ls_ent_sq[e]    = p.sq;
        end
    end
    assign ls_sel_p = ls_pay_t'(ls_sel_pay);

    gyrfalcon_rs #(
        .ENTRIES (RS_LS_ENTRIES),
        .PW      (PW),
        .RW      (RW),
        .PAY_W   (LS_PAY_W),
        .KEEP    (1'b1)
    ) u_rs_ls (
        .clk           (clk),
        .rst_n         (w_aresetn),
        .adv           (adv),
        .flush         (w_flush),
        .ins_valid     (w_dsp_fire && d_mem && !d_exc),
        .ins_ps1       (w_dsp_ps1),
        .ins_ps2       (w_dsp_ps2),
        .ins_rdy1      (w_dsp_rdy1),
        .ins_rdy2      (w_dsp_rdy2),
        .ins_rob       (rob_alloc_idx),
        .ins_pay       (w_ls_pay),
        .full          (ls_full),
        .free_count    (),
        .cdb_valid     (cdb_v),
        .cdb_tag       (cdb_tag),
        .sel_en        (1'b1),
        .elig          (ls_elig),
        .rob_head      (rob_head_idx),
        .sel_valid     (ls_sel_v),
        .sel_idx       (ls_sel_idx),
        .sel_ps1       (ls_sel_ps1),
        .sel_ps2       (ls_sel_ps2),
        .sel_byp1      (ls_sel_byp1),
        .sel_byp2      (ls_sel_byp2),
        .sel_rob       (ls_sel_rob),
        .sel_pay       (ls_sel_pay),
        .dealloc_valid (ls_dealloc_v),
        .dealloc_idx   (ls_dealloc_idx),
        .replay_valid  (ls_replay_v),
        .replay_idx    (ls_replay_idx),
        .ent_valid     (ls_ent_valid),
        .ent_pay       (ls_ent_pay)
    );

    assign prf_raddr[4] = ls_sel_ps1;
    assign prf_raddr[5] = ls_sel_ps2;

    logic          ca_valid;
    logic [RW-1:0] ca_rob;
    logic [3:0]    ca_exc;
    logic [31:0]   ca_addr, ca_rs1, ca_rs2;
    logic          cb_valid, cb_wen;
    logic [PW-1:0] cb_pd;
    logic [31:0]   cb_data, cb_addr, cb_word, cb_rs1;
    logic [RW-1:0] cb_rob;

    gyrfalcon_lsu #(
        .SB_ENTRIES (SB_ENTRIES),
        .RS_ENTRIES (RS_LS_ENTRIES),
        .PW         (PW),
        .RW         (RW)
    ) u_lsu (
        .clk              (clk),
        .rst_n            (w_aresetn),
        .adv              (adv),
        .flush            (w_flush),
        .sq_alloc         (w_dsp_fire && d_mem && d_we && !d_exc),
        .sq_tail          (sq_tail),
        .sq_full          (sq_full),
        .sq_empty         (sq_empty),
        .sq_drained       (sq_drained),
        .sq_commit        (c_commit && h_is_store),
        .ls_ent_valid     (ls_ent_valid),
        .ls_ent_store     (ls_ent_store),
        .ls_ent_sq        (ls_ent_sq),
        .ls_elig          (ls_elig),
        .rs_dealloc_valid (ls_dealloc_v),
        .rs_dealloc_idx   (ls_dealloc_idx),
        .rs_replay_valid  (ls_replay_v),
        .rs_replay_idx    (ls_replay_idx),
        .a_in_valid       (ls_sel_v && !w_flush),
        .a_in_rsidx       (ls_sel_idx),
        .a_in_base        (opnd(ls_sel_byp1, prf_rdata[4], cdb_data)),
        .a_in_rs2         (opnd(ls_sel_byp2, prf_rdata[5], cdb_data)),
        .a_in_imm         (ls_sel_p.imm),
        .a_in_funct3      (ls_sel_p.funct3),
        .a_in_store       (ls_sel_p.store),
        .a_in_sq          (ls_sel_p.sq),
        .a_in_pd          (ls_sel_p.pd),
        .a_in_has_rd      (ls_sel_p.has_rd),
        .a_in_rob         (ls_sel_rob),
        .cdb1_claim       (lsu_cdb1_claim),
        .ca_valid         (ca_valid),
        .ca_rob           (ca_rob),
        .ca_exc           (ca_exc),
        .ca_addr          (ca_addr),
        .ca_rs1           (ca_rs1),
        .ca_rs2           (ca_rs2),
        .cb_valid         (cb_valid),
        .cb_wen           (cb_wen),
        .cb_pd            (cb_pd),
        .cb_data          (cb_data),
        .cb_rob           (cb_rob),
        .cb_addr          (cb_addr),
        .cb_word          (cb_word),
        .cb_rs1           (cb_rs1),
        .dmem_req         (dmem_req),
        .dmem_addr        (dmem_addr),
        .dmem_wstrb       (dmem_wstrb),
        .dmem_wdata       (dmem_wdata),
        .dmem_rdata       (dmem_rdata)
    );

    // =================================================================
    // Head CSR unit (serialized CSR ops, G17)
    // =================================================================
    logic [11:0] hc_addr;
    logic [31:0] hc_rdata, hc_src, hc_wdata;
    logic        hc_exists, hc_wen, hc_ill, hc_is_csr;
    logic [2:0]  hc_f3;
    logic [31:0] csr_mtvec, csr_mepc, csr_irq_cause;
    logic        csr_irq_pending;

    assign prf_raddr[6] = h_pd;
    assign prf_raddr[7] = h_ps1;

    assign hc_is_csr = h_valid && (h_ser == SER_CSR);
    assign hc_addr   = h_insn[31:20];
    assign hc_f3     = h_insn[14:12];
    assign hc_src    = hc_f3[2] ? {27'd0, h_insn[19:15]} : prf_rdata[7];
    // csrrw/csrrwi always write; csrrs/csrrc (and immediates) only with a
    // nonzero rs1 / zimm field (the privileged spec's no-write rule).
    assign hc_wen    = (hc_f3[1:0] == CSR_RW) || (h_insn[19:15] != 5'd0);
    always_comb begin
        unique case (hc_f3[1:0])
            CSR_RS:  hc_wdata = hc_rdata | hc_src;
            CSR_RC:  hc_wdata = hc_rdata & ~hc_src;
            default: hc_wdata = hc_src;
        endcase
    end
    assign hc_ill = hc_is_csr && (!hc_exists || (hc_wen && (hc_addr[11:10] == 2'b11)));

    // =================================================================
    // Commit
    // =================================================================
    logic c_irq, c_exc, c_ser_go, c_fence_go, c_normal;
    logic c_mret, c_fencei, c_csr_wb;
    logic [3:0] c_exc_code;

    assign c_irq      = h_valid && csr_irq_pending;
    assign c_exc_code = hc_ill ? EXC_ILL : h_exc;
    assign c_exc      = h_valid && !c_irq &&
                        ((h_done && (h_exc != EXC_NONE)) || hc_ill);
    assign c_ser_go   = h_valid && !c_irq && !c_exc && (h_ser != SER_NONE) &&
                        ((h_ser != SER_FENCEI) || sq_drained);
    assign c_fence_go = h_valid && !c_irq && !c_exc && h_done && h_fence && sq_drained;
    assign c_normal   = h_valid && !c_irq && !c_exc && h_done && !h_fence &&
                        (h_ser == SER_NONE);

    assign c_trap   = c_irq || c_exc;
    assign c_commit = c_ser_go || c_fence_go || c_normal;
    assign c_retire = c_trap || c_commit;
    assign c_mret   = c_ser_go && (h_ser == SER_MRET);
    assign c_fencei = c_ser_go && (h_ser == SER_FENCEI);
    assign c_csr_wb = c_ser_go && (h_ser == SER_CSR) && (h_rd != 5'd0);

    assign w_flush = c_trap || c_mret || c_fencei || (c_normal && h_mispredict);
    assign w_redirect_pc = c_trap ? csr_mtvec :
                           c_mret ? csr_mepc  :
                           c_fencei ? h_pc + 32'd4 : h_next_pc;

    always_comb begin
        c_trap_tval = 32'd0;
        if (c_irq) begin
            c_trap_cause = csr_irq_cause;
        end else begin
            unique case (c_exc_code)
                EXC_ECALL:  c_trap_cause = {1'b0, MCAUSE_ECALL_M};
                EXC_EBREAK: begin
                    c_trap_cause = {1'b0, MCAUSE_EBREAK};
                    c_trap_tval  = h_pc;
                end
                EXC_IALIGN: begin
                    c_trap_cause = {1'b0, MCAUSE_IALIGN};
                    c_trap_tval  = h_next_pc;
                end
                EXC_LALIGN: begin
                    c_trap_cause = {1'b0, MCAUSE_LALIGN};
                    c_trap_tval  = h_mem_addr;
                end
                EXC_SALIGN: begin
                    c_trap_cause = {1'b0, MCAUSE_SALIGN};
                    c_trap_tval  = h_mem_addr;
                end
                default: begin
                    c_trap_cause = {1'b0, MCAUSE_ILL};
                    c_trap_tval  = h_insn;
                end
            endcase
        end
    end

    // Progress after mret (peregrine TASK-007): the instruction after an
    // mret is not interruptible until it leaves the head.
    logic r_mret_shadow, w_irq_block;
    assign w_irq_block = c_mret || (r_mret_shadow && !c_retire);
    `ALWAYS_FF_RST(clk, w_aresetn,
        if (`RST_ASSERTED(w_aresetn)) r_mret_shadow <= 1'b0;
        else if (adv)                 r_mret_shadow <= w_irq_block;
    )

    rv32_csr #(
        .M_EXT     (M_EXT),
        .A_EXT     (1'b0),
        .BUSERR_EN (1'b0)
    ) u_csr (
        .clk          (clk),
        .rst_n        (w_aresetn),
        .raddr        (hc_addr),
        .rdata        (hc_rdata),
        .r_exists     (hc_exists),
        .wen          (adv && c_ser_go && (h_ser == SER_CSR) && hc_wen),
        .waddr        (hc_addr),
        .wdata        (hc_wdata),
        .trap_take    (adv && c_trap),
        .trap_cause   (c_trap_cause),
        .trap_epc     (h_pc),
        .trap_tval    (c_trap_tval),
        .mret_take    (adv && c_mret),
        .irq_block    (w_irq_block),
        .irq_software (irq_software),
        .irq_timer    (irq_timer),
        .irq_external (irq_external),
        .irq_buserr   (1'b0),
        .buserr_info  (32'd0),
        .buserr_clear (),
        .mtvec        (csr_mtvec),
        .mepc         (csr_mepc),
        .irq_pending  (csr_irq_pending),
        .irq_cause    (csr_irq_cause)
    );

    // =================================================================
    // CDBs and completion ports
    // =================================================================
    // CDB0: the head CSR unit's rd (nothing else is in flight behind a
    // serializing instruction), else an M result, else ALU0 (held while
    // an M result has the bus).  CDB1: ALU1 or the load writeback.
    assign cdb_v[0]    = c_csr_wb || (m_out_v ? m_has_rd : g_alu[0].o_wen);
    assign cdb_tag[0]  = c_csr_wb ? h_pd : m_out_v ? m_pd : g_alu[0].r_x_pay.pd;
    assign cdb_data[0] = c_csr_wb ? hc_rdata : m_out_v ? m_data : g_alu[0].o_result;
    assign cdb_v[1]    = g_alu[1].o_wen || cb_wen;
    assign cdb_tag[1]  = cb_wen ? cb_pd : g_alu[1].r_x_pay.pd;
    assign cdb_data[1] = cb_wen ? cb_data : g_alu[1].o_result;

    always_comb begin
        // port 0: an M result, else ALU0
        if (m_out_v) begin
            cmp_valid[0]      = 1'b1;
            cmp_idx[0]        = m_rob;
            cmp_exc[0]        = EXC_NONE;
            cmp_set_npc[0]    = 1'b0;
            cmp_next_pc[0]    = '0;
            cmp_mispredict[0] = 1'b0;
            cmp_rs1[0]        = m_rs1;
            cmp_rs2[0]        = m_rs2;
        end else begin
            cmp_valid[0]      = g_alu[0].r_x_valid;
            cmp_idx[0]        = g_alu[0].r_x_rob;
            cmp_exc[0]        = g_alu[0].o_mis ? EXC_IALIGN : EXC_NONE;
            cmp_set_npc[0]    = 1'b1;
            cmp_next_pc[0]    = g_alu[0].o_next_pc;
            cmp_mispredict[0] = g_alu[0].o_mispredict;
            cmp_rs1[0]        = g_alu[0].r_x_rs1;
            cmp_rs2[0]        = g_alu[0].r_x_rs2;
        end
        cmp_mem_addr[0]   = '0;
        cmp_mem_rdata[0]  = '0;
        // port 1: ALU1 or the load writeback
        if (cb_valid) begin
            cmp_valid[1]      = 1'b1;
            cmp_idx[1]        = cb_rob;
            cmp_exc[1]        = EXC_NONE;
            cmp_set_npc[1]    = 1'b0;
            cmp_next_pc[1]    = '0;
            cmp_mispredict[1] = 1'b0;
            cmp_mem_addr[1]   = cb_addr;
            cmp_mem_rdata[1]  = cb_word;
            cmp_rs1[1]        = cb_rs1;
            cmp_rs2[1]        = '0;
        end else begin
            cmp_valid[1]      = g_alu[1].r_x_valid && !g_alu[1].r_x_pay.m_op;
            cmp_idx[1]        = g_alu[1].r_x_rob;
            cmp_exc[1]        = g_alu[1].o_mis ? EXC_IALIGN : EXC_NONE;
            cmp_set_npc[1]    = 1'b1;
            cmp_next_pc[1]    = g_alu[1].o_next_pc;
            cmp_mispredict[1] = g_alu[1].o_mispredict;
            cmp_mem_addr[1]   = '0;
            cmp_mem_rdata[1]  = '0;
            cmp_rs1[1]        = g_alu[1].r_x_rs1;
            cmp_rs2[1]        = g_alu[1].r_x_rs2;
        end
        // port 2: the LSU's address stage
        cmp_valid[2]      = ca_valid;
        cmp_idx[2]        = ca_rob;
        cmp_exc[2]        = ca_exc;
        cmp_set_npc[2]    = 1'b0;
        cmp_next_pc[2]    = '0;
        cmp_mispredict[2] = 1'b0;
        cmp_mem_addr[2]   = ca_addr;
        cmp_mem_rdata[2]  = '0;
        cmp_rs1[2]        = ca_rs1;
        cmp_rs2[2]        = ca_rs2;
    end

    // =================================================================
    // RVFI (commit)
    // =================================================================
    logic [63:0] r_order;
    `ALWAYS_FF_RST(clk, w_aresetn,
        if (`RST_ASSERTED(w_aresetn)) r_order <= '0;
        else if (rvfi_valid)          r_order <= r_order + 64'd1;
    )

    logic [1:0]  rv_off;
    logic [3:0]  rv_size_mask;
    logic [31:0] rv_data_mask;
    logic        rv_mem;
    assign rv_off = h_mem_addr[1:0];
    always_comb begin
        unique case (h_insn[13:12])
            2'b00:   begin rv_size_mask = 4'b0001; rv_data_mask = 32'h0000_00FF; end
            2'b01:   begin rv_size_mask = 4'b0011; rv_data_mask = 32'h0000_FFFF; end
            default: begin rv_size_mask = 4'b1111; rv_data_mask = 32'hFFFF_FFFF; end
        endcase
    end
    assign rv_mem = c_commit && (h_is_load || h_is_store);

    assign rvfi_valid      = w_aresetn && adv && c_retire;
    assign rvfi_order      = r_order;
    assign rvfi_pc_rdata   = h_pc;
    assign rvfi_pc_wdata   = w_flush ? w_redirect_pc : h_next_pc;
    assign rvfi_insn       = h_insn;
    assign rvfi_trap       = c_trap;
    assign rvfi_trap_cause = c_trap ? c_trap_cause : 32'd0;
    assign rvfi_rs1_addr   = h_insn[19:15];
    assign rvfi_rs2_addr   = h_insn[24:20];
    assign rvfi_rs1_rdata  = (h_ser == SER_CSR) ? prf_rdata[7] : h_rs1;
    assign rvfi_rs2_rdata  = h_rs2;
    assign rvfi_rd_addr    = (c_commit && (h_rd != 5'd0)) ? h_rd : 5'd0;
    assign rvfi_rd_wdata   = (c_commit && (h_rd != 5'd0))
                             ? ((h_ser == SER_CSR) ? hc_rdata : prf_rdata[6]) : 32'd0;
    assign rvfi_mem_addr   = rv_mem ? {h_mem_addr[31:2], 2'b00} : 32'd0;
    assign rvfi_mem_rmask  = (rv_mem && h_is_load)  ? (rv_size_mask << rv_off) : 4'd0;
    assign rvfi_mem_wmask  = (rv_mem && h_is_store) ? (rv_size_mask << rv_off) : 4'd0;
    assign rvfi_mem_rdata  = (rv_mem && h_is_load)  ? h_mem_rdata : 32'd0;
    assign rvfi_mem_wdata  = (rv_mem && h_is_store)
                             ? ((h_rs2 & rv_data_mask) << {rv_off, 3'b000}) : 32'd0;
    assign rvfi_bp_pred_taken  = 1'b0;
    assign rvfi_bp_pred_target = 32'd0;
    assign rvfi_bp_mispredict  = c_normal && h_mispredict;
    assign rvfi_rob_idx        = rob_head_idx;

endmodule : gyrfalcon_core

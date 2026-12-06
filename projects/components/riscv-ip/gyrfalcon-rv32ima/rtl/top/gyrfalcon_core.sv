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
//          issuing past a busy divide (G11).  Stage 3 widens the in-order
//          ends to two (DISPATCH_W = COMMIT_W = 2, G10): a fetch pair and
//          a two-slot fetch buffer, two decodes and two renames a cycle
//          with the intra-pair bypass, two ROB allocations, a second
//          insert port on each ALU station, and two commits a cycle
//          (RVFI NRET = 2).  Stage 4 adds the predictor (BP_EN = 1,
//          rv32_bpred looked up on the fetch pair, trained at commit, G12)
//          and CKPT_RESTORE recovery (RECOVERY_MODE = 1, G8, G13): each
//          branch and JALR takes one of NUM_CKPT rename checkpoints at
//          dispatch, and a mispredict restores it from the ALU's resolution
//          (same cycle, RESTORE_REG = 0, the G22 pick) instead of commit.
//
//          The machine, front to back:
//          - Fetch.  r_pc addresses the instruction memory (combinational
//            read, the cacheless contract), which returns the 8-byte-
//            aligned pair holding it (G12): two instructions, or one when
//            the PC is at offset 4.  They land in the two-slot fetch
//            buffer r_fb_* (slot 0 older), as many as fit after this
//            cycle's dispatch; the PC advances by what was taken, so a
//            pair that dispatches only its first slot keeps the second
//            rather than refetching it.  The predictor's guess for each slot
//            steers the PC: a predicted-taken slot ends the take and fetch
//            follows its target.  Decode repairs what fetch got wrong
//            without a branch's resolution: a JAL whose followed next PC is
//            not its target, and a non-control slot predicted taken (a
//            stale entry), redirect at dispatch and drop what was fetched
//            behind them.
//          - Decode / rename / dispatch, one stage from the fetch buffer,
//            two slots (DISPATCH_W = 2): rv32i_decode and rv32i_imm_gen per
//            slot, the map-table reads with the intra-pair bypass, a free-
//            list pop per rd other than x0, the ROB entries, and the
//            station entries (ALU0 or ALU1 by free space, slot 1 seeing
//            slot 0's choice; or LS; a store also takes its store-buffer
//            entry).  Slot 0 stalls on a full ROB, station or store buffer;
//            slot 1 dispatches only with slot 0 and only when slot 0 is not
//            a jump or serializing, it is not serializing itself, the pair
//            does not hold two memory operations (one LS insert a cycle),
//            slot 0 does not redirect, and the checkpoints have room for the
//            pair's branches.  A branch or JALR also stalls on a full
//            checkpoint ring (CKPT_RESTORE).  A source the instruction does not use renames to p0
//            (always ready, reads zero), so LUI's operand a is zero without
//            a special case.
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
//            CDB1 = ALU1 or the LSU's load writeback (or the head A unit's
//            rd write, A_EXT), the LSU first: ALU1 does not select an ALU op
//            in a cycle the LSU has a load in its address stage (G11), nor
//            when the head A unit claims CDB1.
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
//            divider and empties the multiplier; a restore cancels a divide
//            or multiply younger than the branch.
//          - Commit, up to two a cycle.  Slot 1 (the entry behind the
//            head) commits with slot 0 only when slot 0 commits normally
//            without a flush and slot 1 is a plain done instruction: no
//            exception, fence, serializing kind or mispredict.  Those wait
//            to reach the head, so traps, recovery and rv32_csr stay
//            single-slot.  Two stores may commit together.  At the head: an interrupt (pending and
//            enabled) is taken on the head instruction instead of it; a
//            done entry with an exception traps; a done entry commits (a
//            store marks its buffer entry committed; fence and fence.i
//            wait first until every committed store has drained).  A trap, an mret
//            and a fence.i flush: ROB, stations, units and the uncommitted
//            store-buffer entries are emptied, the speculative map takes the
//            committed map, and fetch restarts.  A mispredict (a branch or
//            JALR whose next PC is not the one fetch followed) flushes the
//            same way at commit under FLUSH_RESTART (G8); under CKPT_RESTORE
//            the oldest resolving mispredict restores its checkpoint in
//            its resolution cycle: the map, free-list head, ROB tail,
//            store-buffer tail and checkpoint ring cut back to the branch,
//            younger station entries, execute registers and M-unit work are
//            killed, and fetch restarts at the resolved next PC.  Precise by construction: nothing writes
//            the committed map, the CSR file or memory before its
//            instruction is at the head.
//          - gyrfalcon-A (A_EXT = 1, stage 6, G20): LR, SC and the AMOs
//            dispatch into the ROB only (no station, no store-buffer entry),
//            one in flight at a time, and execute at the head, once every
//            committed store has drained and the data port is idle, through
//            the head A unit: a read (LR, AMO), the AMO's new value, a write
//            (a successful SC, AMO), then commit with rd on CDB1 (claimed a
//            cycle ahead, as a load claims it: younger ALU and M work may own
//            CDB0 that cycle).  Younger
//            instructions keep dispatching and executing behind it, except
//            that a load dispatched behind an A op is not eligible to issue
//            until the A op has left the ROB (its LS payload carries the A
//            op's generation, so an older load is never held by a younger A
//            op); so the LSU has nothing for the port when the unit starts,
//            and the unit takes it.  One reservation (a word address
//            and a valid bit): LR sets it, any SC, trap, interrupt or mret
//            clears it.  No interrupt is taken once the unit has started (its
//            accesses cannot be undone).  Faults: a misaligned LR is a load
//            address misaligned, a misaligned SC or AMO a store one; an LR
//            whose read fails is a load access fault, an AMO a store/AMO
//            access fault; a failed SC or AMO write is the store bus error
//            the wrapper reports (imprecise, as every store's).  aq / rl need
//            nothing more: at the head with the buffer drained every
//            ordering holds (§4.9).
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
//   - DISPATCH_W, COMMIT_W: 2 (stage 3, G10); 1 builds the scalar
//     bring-up core as an A/B.  The fetch pair is built either way.
//   - NUM_PREGS, ROB_ENTRIES: 64 and 32 (G3, G4; NUM_PREGS = 32 +
//     ROB_ENTRIES is checked by gyrfalcon_rename).
//   - RS_ALU_ENTRIES, RS_LS_ENTRIES: 4 and 6 (G11).
//   - SB_ENTRIES: 8 (G14).
//   - RECOVERY_MODE: 1 CKPT_RESTORE (default, stage 4); 0 FLUSH_RESTART.
//   - NUM_CKPT: 4 branch checkpoints, a power of two of at least 2 (G13).
//   - RESTORE_REG: 0 (default, G22) restores in the resolution cycle; 1
//     the variant that restores from the registered mispredict a cycle later.
//   - M_EXT: 1 builds the M unit (stage 2); 0 leaves the M encodings
//     illegal.
//   - MUL_DSP: 1 (default) multiplies in the pipelined two-cycle multiplier
//     (a DSP product on the FPGA; Micro Architect 2026-11-29, best performance);
//     0 multiplies iteratively in rv32_mdu beside the divide.
//   - BP_EN: 1 (stage 4) builds rv32_bpred with FETCH_W = 2; 0 predicts
//     not taken.  BTB_ENTRIES, BHT_ENTRIES: 32 and 256 (P5).
//   - CACHE_EN: 0, the cacheless build (stage 5 adds the caches).
//   - A_EXT: 1 builds gyrfalcon-A (stage 6, PRD §4.9, G20): lr.w, sc.w and
//     the nine word AMOs, executed at the ROB head by the head A unit; 0
//     (default) leaves the AMO opcode illegal and builds none of it.

`timescale 1ns / 1ps

`include "reset_defs.svh"

module gyrfalcon_core #(
    parameter logic [31:0] RESET_ADDR     = 32'h0000_0000,
    parameter int          DISPATCH_W     = 2,
    parameter int          COMMIT_W       = 2,
    parameter int          NUM_PREGS      = 64,
    parameter int          ROB_ENTRIES    = 32,
    parameter int          RS_ALU_ENTRIES = 4,
    parameter int          RS_LS_ENTRIES  = 6,
    parameter int          SB_ENTRIES     = 8,
    parameter int          RECOVERY_MODE  = 1,
    parameter int          NUM_CKPT       = 4,
    parameter bit          RESTORE_REG    = 1'b0,
    parameter bit          M_EXT          = 1'b1,
    parameter bit          MUL_DSP        = 1'b1,
    parameter bit          BP_EN          = 1'b1,
    parameter int          BTB_ENTRIES    = 32,
    parameter int          BHT_ENTRIES    = 256,
    parameter bit          CACHE_EN       = 1'b0,
    parameter bit          A_EXT          = 1'b0,
    parameter logic [31:0] UC_BASE        = 32'h1000_0000,
    parameter logic [31:0] UC_MASK        = 32'hF000_0000
) (
    input  logic        clk,
    input  logic        rst_n,
    input  logic        mem_wait,
    output logic [31:0] imem_addr,
    output logic [31:0] imem_addr_next, // r_pc after this edge (the I$ read address)
    input  logic [63:0] imem_rdata,     // the 8-byte-aligned pair holding imem_addr
    input  logic        imem_stall,     // CACHE_EN: the pair is not there yet
    input  logic        imem_fault,     // CACHE_EN: the pair's refill failed
    // Data port.  dmem_req is a request presented (gated by mem_wait); in the
    // cacheless build (CACHE_EN = 0) it is taken at once and answered with
    // dmem_rdata the next cycle, and dmem_ready / dmem_rvalid / dmem_rerr are
    // not read.  CACHE_EN = 1: valid / ready, one response per request.
    output logic        dmem_req,
    input  logic        dmem_ready,
    output logic [31:0] dmem_addr,
    input  logic [31:0] dmem_rdata,
    input  logic        dmem_rvalid,
    input  logic        dmem_rerr,
    output logic [3:0]  dmem_wstrb,
    output logic [31:0] dmem_wdata,
    // fence.i at the head (CACHE_EN): fencei_req while the wrapper cleans the
    // D$ and invalidates the I$; fencei_done when both are done.
    output logic        fencei_req,
    input  logic        fencei_done,
    input  logic        irq_software,
    input  logic        irq_timer,
    input  logic        irq_external,
    // Bus-error report (CACHE_EN, peregrine TASK-005): platform interrupt 16,
    // mbuserr's value, and its clear.
    input  logic        irq_buserr,
    input  logic [31:0] buserr_info,
    output logic        buserr_clear,
    // RVFI, NRET = COMMIT_W retirements a cycle; slot 0 is the older.
    output logic [COMMIT_W-1:0]        rvfi_valid,
    output logic [COMMIT_W-1:0][63:0]  rvfi_order,
    output logic [COMMIT_W-1:0][31:0]  rvfi_pc_rdata,
    output logic [COMMIT_W-1:0][31:0]  rvfi_pc_wdata,
    output logic [COMMIT_W-1:0][31:0]  rvfi_insn,
    output logic [COMMIT_W-1:0]        rvfi_trap,
    output logic [COMMIT_W-1:0][4:0]   rvfi_rs1_addr,
    output logic [COMMIT_W-1:0][4:0]   rvfi_rs2_addr,
    output logic [COMMIT_W-1:0][31:0]  rvfi_rs1_rdata,
    output logic [COMMIT_W-1:0][31:0]  rvfi_rs2_rdata,
    output logic [COMMIT_W-1:0][4:0]   rvfi_rd_addr,
    output logic [COMMIT_W-1:0][31:0]  rvfi_rd_wdata,
    output logic [COMMIT_W-1:0][31:0]  rvfi_mem_addr,
    output logic [COMMIT_W-1:0][3:0]   rvfi_mem_rmask,
    output logic [COMMIT_W-1:0][3:0]   rvfi_mem_wmask,
    output logic [COMMIT_W-1:0][31:0]  rvfi_mem_rdata,
    output logic [COMMIT_W-1:0][31:0]  rvfi_mem_wdata,
    output logic [COMMIT_W-1:0][31:0]  rvfi_trap_cause,
    // Predictor observation (peregrine's RVFI extras; with BP_EN = 0 the
    // guess is always not-taken).
    output logic [COMMIT_W-1:0]        rvfi_bp_pred_taken,
    output logic [COMMIT_W-1:0][31:0]  rvfi_bp_pred_target,
    output logic [COMMIT_W-1:0]        rvfi_bp_mispredict,
    // Out-of-order observation (G19): the retiring instruction's ROB
    // index, its issue sequence number (the order the stations selected
    // in, ALU0 / ALU1 / LS within a cycle) and its dispatch-to-commit
    // latency in cycles (mod 2^16).
    output logic [COMMIT_W-1:0][$clog2(ROB_ENTRIES)-1:0] rvfi_rob_idx,
    output logic [COMMIT_W-1:0][15:0]  rvfi_iss_seq,
    output logic [COMMIT_W-1:0][15:0]  rvfi_dsp_lat
);

    import rv32i_pkg::*;
    import rv32_csr_pkg::*;
    import gyrfalcon_pkg::*;

    localparam int PW  = $clog2(NUM_PREGS);
    localparam int RW  = $clog2(ROB_ENTRIES);
    localparam int SW  = $clog2(SB_ENTRIES);
    localparam int AEW = (RS_ALU_ENTRIES > 1) ? $clog2(RS_ALU_ENTRIES) : 1;
    localparam int LEW = (RS_LS_ENTRIES > 1) ? $clog2(RS_LS_ENTRIES) : 1;
    localparam int STW = 16;    // G19 stamp width
    localparam int CKW = $clog2(NUM_CKPT);
    localparam bit CKPT = (RECOVERY_MODE == CKPT_RESTORE);

    localparam logic [6:0] OPC_OP     = 7'b0110011;
    localparam logic [6:0] OPC_OP_IMM = 7'b0010011;
    localparam logic [6:0] OPC_LOAD   = 7'b0000011;
    localparam logic [6:0] OPC_STORE  = 7'b0100011;
    localparam logic [6:0] OPC_BRANCH = 7'b1100011;
    localparam logic [6:0] OPC_JALR   = 7'b1100111;
    localparam logic [6:0] OPC_JAL    = 7'b1101111;
    localparam logic [6:0] OPC_SYSTEM = 7'b1110011;
    localparam logic [6:0] OPC_FENCE  = 7'b0001111;
    localparam logic [6:0] OPC_AMO    = 7'b0101111;

    localparam logic [1:0] CSR_RW = 2'b01;
    localparam logic [1:0] CSR_RS = 2'b10;
    localparam logic [1:0] CSR_RC = 2'b11;

    initial begin
        if (DISPATCH_W < 1 || DISPATCH_W > 2 || COMMIT_W < 1 || COMMIT_W > 2)
            $error("gyrfalcon_core: DISPATCH_W and COMMIT_W are 1 or 2");
        if (RECOVERY_MODE != FLUSH_RESTART && RECOVERY_MODE != CKPT_RESTORE)
            $error("gyrfalcon_core: RECOVERY_MODE is FLUSH_RESTART (0) or CKPT_RESTORE (1)");
        if (NUM_CKPT < 2 || (NUM_CKPT & (NUM_CKPT - 1)) != 0)
            $error("gyrfalcon_core: NUM_CKPT must be a power of two >= 2");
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

    // CKPT_RESTORE restore this cycle (declared early for fetch and
    // dispatch): the mispredicted branch's ROB index, checkpoint and
    // resolved next PC.  Never valid in FLUSH_RESTART.
    logic          w_rs_v;
    logic [31:0]   w_rs_tgt;

    // =================================================================
    // Fetch: the pair, and the two-slot fetch buffer
    // =================================================================
    logic [31:0]      r_pc;
    logic [1:0]       r_fb_v;       // r_fb_v[1] implies r_fb_v[0]
    logic [1:0][31:0] r_fb_pc;
    logic [1:0][31:0] r_fb_insn;
    logic [1:0]       r_fb_pt;      // the predictor's guess: taken
    logic [1:0]       r_fb_flt;     // the fetch faulted (EXC_IFAULT at dispatch)
    logic [1:0][31:0] r_fb_npc;     // the next PC fetch followed

    logic [1:0]  w_fire;            // slot dispatches this cycle
    logic        w_dec_redirect;    // a dispatching slot fetch followed wrongly
    logic [31:0] w_dec_target;

    assign imem_addr = r_pc;

    // The predictor (stage 4, G12): both slots of the pair holding r_pc are
    // looked up; the first predicted-taken word ends what fetch takes.
    // Trained at commit (below), so a wrong-path branch never trains it.
    logic [1:0]       bp_taken;
    logic [1:0][31:0] bp_target;
    logic             bp_upd_v, bp_upd_cond, bp_upd_uncond, bp_upd_taken, bp_upd_pt;
    logic [31:0]      bp_upd_pc, bp_upd_target;

    rv32_bpred #(
        .FETCH_W     (2),
        .BP_EN       (BP_EN),
        .BTB_ENTRIES (BTB_ENTRIES),
        .BHT_ENTRIES (BHT_ENTRIES)
    ) u_bpred (
        .clk            (clk),
        .rst_n          (w_aresetn),
        .lookup_pc      (r_pc),
        .pred_taken     (bp_taken),
        .pred_target    (bp_target),
        .upd_valid      (bp_upd_v),
        .upd_pc         (bp_upd_pc),
        .upd_cond       (bp_upd_cond),
        .upd_uncond     (bp_upd_uncond),
        .upd_taken      (bp_upd_taken),
        .upd_target     (bp_upd_target),
        .upd_pred_taken (bp_upd_pt)
    );

    // The fetched words: word 0 at r_pc, word 1 behind it (offset 0 only).
    logic        w_fp0_t, w_fp1_t, w_last_t;
    logic [31:0] w_fp0_npc, w_fp1_npc, w_last_tgt, w_pc_seq;
    // The I$ (CACHE_EN): a stall delivers nothing; a faulted fetch
    // delivers one word, not followed by a prediction.
    logic w_f_stall, w_f_flt;
    assign w_f_stall = CACHE_EN && imem_stall;
    assign w_f_flt   = CACHE_EN && imem_fault;
    assign w_fp0_t   = !w_f_flt && (r_pc[2] ? bp_taken[1] : bp_taken[0]);
    assign w_fp1_t   = bp_taken[1];
    assign w_fp0_npc = w_fp0_t ? (r_pc[2] ? bp_target[1] : bp_target[0]) : r_pc + 32'd4;
    assign w_fp1_npc = w_fp1_t ? bp_target[1] : r_pc + 32'd8;

    // What the buffer keeps after this cycle's dispatch, and what fetch adds.
    logic [1:0]  w_fb_cnt, w_fb_rem, w_fb_take, w_f_avail;
    logic [31:0] w_rem_pc, w_rem_insn;
    logic [31:0] w_f_insn0, w_f_insn1;
    assign w_fb_cnt   = 2'(r_fb_v[0]) + 2'(r_fb_v[1]);
    assign w_fb_rem   = w_fb_cnt - (2'(w_fire[0]) + 2'(w_fire[1]));
    assign w_rem_pc   = w_fire[0] ? r_fb_pc[1]   : r_fb_pc[0];
    assign w_rem_insn = w_fire[0] ? r_fb_insn[1] : r_fb_insn[0];
    assign w_f_avail  = w_f_stall ? 2'd0 : (r_pc[2] || w_fp0_t || w_f_flt) ? 2'd1 : 2'd2;
    assign w_fb_take  = (w_fb_rem == 2'd2) ? 2'd0 :
                        (w_fb_rem == 2'd1) ? ((w_f_avail != 2'd0) ? 2'd1 : 2'd0) : w_f_avail;
    assign w_f_insn0  = w_f_flt ? 32'd0 : r_pc[2] ? imem_rdata[63:32] : imem_rdata[31:0];
    assign w_f_insn1  = imem_rdata[63:32];
    // The last word taken decides the next fetch PC: its predicted target
    // when it is predicted taken, else the next sequential word.
    assign w_last_t   = (w_fb_take == 2'd2) ? w_fp1_t : w_fp0_t;
    assign w_last_tgt = (w_fb_take == 2'd2) ? bp_target[1] : w_fp0_npc;
    assign w_pc_seq   = (w_fb_take != 2'd0 && w_last_t) ? w_last_tgt
                                                         : r_pc + {w_fb_take, 2'b00};

    // The next fetch PC; also the I$'s read address (imem_addr_next).
    logic [31:0] w_pc_d;
    assign w_pc_d = w_flush        ? w_redirect_pc :
                    w_rs_v         ? w_rs_tgt      :
                    w_dec_redirect ? w_dec_target  : w_pc_seq;
    assign imem_addr_next = w_pc_d;

    `ALWAYS_FF_RST(clk, w_aresetn,
        if (`RST_ASSERTED(w_aresetn)) begin
            r_pc   <= RESET_ADDR;
            r_fb_v <= 2'b00;
        end else if (adv) begin
            r_pc <= w_pc_d;
            if (w_flush || w_rs_v || w_dec_redirect) begin
                r_fb_v <= 2'b00;
            end else begin
                r_fb_v <= (w_fb_rem + w_fb_take == 2'd2) ? 2'b11 :
                          (w_fb_rem + w_fb_take == 2'd1) ? 2'b01 : 2'b00;
            end
        end
    )

    always_ff @(posedge clk) begin
        if (adv) begin
            if (w_fb_rem == 2'd1) begin
                r_fb_pc[0]   <= w_rem_pc;
                r_fb_insn[0] <= w_rem_insn;
                r_fb_pt[0]   <= w_fire[0] ? r_fb_pt[1]  : r_fb_pt[0];
                r_fb_npc[0]  <= w_fire[0] ? r_fb_npc[1] : r_fb_npc[0];
                r_fb_flt[0]  <= w_fire[0] ? r_fb_flt[1] : r_fb_flt[0];
                r_fb_pc[1]   <= r_pc;
                r_fb_insn[1] <= w_f_insn0;
                r_fb_pt[1]   <= w_fp0_t;
                r_fb_npc[1]  <= w_fp0_npc;
                r_fb_flt[1]  <= w_f_flt;
            end else if (w_fb_rem == 2'd0) begin
                r_fb_pc[0]   <= r_pc;
                r_fb_insn[0] <= w_f_insn0;
                r_fb_pt[0]   <= w_fp0_t;
                r_fb_npc[0]  <= w_fp0_npc;
                r_fb_flt[0]  <= w_f_flt;
                r_fb_pc[1]   <= r_pc + 32'd4;
                r_fb_insn[1] <= w_f_insn1;
                r_fb_pt[1]   <= w_fp1_t;
                r_fb_npc[1]  <= w_fp1_npc;
                r_fb_flt[1]  <= 1'b0;
            end
        end
    end

    // =================================================================
    // Decode (two slots)
    // =================================================================
    alu_op_e     [1:0] d_alu_op;
    logic        [1:0] d_src_a_pc, d_src_b_imm, d_rd_wen, d_mem, d_we;
    logic        [1:0] d_branch, d_jump, d_jalr, d_csr, d_mret, d_m, d_a;
    logic [1:0][3:0]   d_halt;
    logic [1:0][31:0]  d_imm;
    logic [1:0][2:0]   d_f3;
    logic [1:0][4:0]   d_rs1, d_rs2, d_rd;
    logic        [1:0] d_exc, d_fence, d_fencei, d_ecall_brk, d_serial;
    logic        [1:0] d_uses1, d_uses2, d_has_rd, d_to_alu, d_jal_ok;
    ser_e        [1:0] d_ser;
    logic [1:0][31:0]  d_jal_target;
    logic        [1:0] d_ctl, d_ckpt, d_redir;
    logic [1:0][31:0]  d_pnpc, d_redir_tgt;

    for (genvar s = 0; s < 2; s++) begin : g_dec
        logic [31:0] w_insn;
        logic [6:0]  w_opc;
        assign w_insn = r_fb_insn[s];
        assign w_opc  = w_insn[6:0];

        // A faulted fetch carries a zero word (decode calls it illegal) and
        // completes at dispatch as an instruction access fault (mtval = pc).
        logic [3:0] w_halt_dec;
        assign d_halt[s] = r_fb_flt[s] ? EXC_IFAULT : w_halt_dec;

        rv32i_decode #(
            .M_EXT (M_EXT),
            .ZICSR (1'b1),
            .A_EXT (A_EXT)
        ) u_decode (
            .insn          (w_insn),
            .alu_op        (d_alu_op[s]),
            .imm_sel       (),
            .alu_src_a_pc  (d_src_a_pc[s]),
            .alu_src_b_imm (d_src_b_imm[s]),
            .rd_wen        (d_rd_wen[s]),
            .dmem_req      (d_mem[s]),
            .dmem_we       (d_we[s]),
            .dmem_size     (),
            .branch        (d_branch[s]),
            .jump          (d_jump[s]),
            .jalr          (d_jalr[s]),
            .halt_cause    (w_halt_dec),
            .csr_stub      (),
            .m_op          (d_m[s]),
            .csr_op        (d_csr[s]),
            .mret          (d_mret[s]),
            .a_op          (d_a[s])
        );

        rv32i_imm_gen u_imm_gen (
            .insn (w_insn),
            .imm  (d_imm[s])
        );

        assign d_f3[s]  = w_insn[14:12];
        assign d_rs1[s] = w_insn[19:15];
        assign d_rs2[s] = w_insn[24:20];
        assign d_rd[s]  = w_insn[11:7];
        assign d_exc[s] = (d_halt[s] != EXC_NONE);
        assign d_fence[s]  = (w_opc == OPC_FENCE) && (d_f3[s] == 3'b000) && !d_exc[s];
        assign d_fencei[s] = (w_opc == OPC_FENCE) && (d_f3[s] == 3'b001) && !d_exc[s];
        assign d_ecall_brk[s] = (d_halt[s] == EXC_ECALL) || (d_halt[s] == EXC_EBREAK);
        assign d_ser[s]    = d_csr[s] ? SER_CSR : d_mret[s] ? SER_MRET :
                             d_fencei[s] ? SER_FENCEI : SER_NONE;
        // An A op (A_EXT) goes to no station: the head A unit executes it,
        // and it reaches the head not done.
        assign d_serial[s] = (d_ser[s] != SER_NONE) || d_ecall_brk[s];
        assign d_uses1[s]  = (w_opc == OPC_OP) || (w_opc == OPC_OP_IMM) || (w_opc == OPC_LOAD) ||
                             (w_opc == OPC_STORE) || (w_opc == OPC_BRANCH) ||
                             (w_opc == OPC_JALR) || (d_csr[s] && !d_f3[s][2]) || d_a[s];
        assign d_uses2[s]  = (w_opc == OPC_OP) || (w_opc == OPC_STORE) || (w_opc == OPC_BRANCH) ||
                             d_a[s];
        assign d_has_rd[s] = d_rd_wen[s] && (d_rd[s] != 5'd0) && !d_exc[s];
        assign d_to_alu[s] = !d_exc[s] && !d_serial[s] && !d_mem[s] && !d_fence[s] && !d_a[s];
        assign d_jal_target[s] = r_fb_pc[s] + d_imm[s];
        assign d_jal_ok[s]     = d_jump[s] && !d_exc[s] && (d_jal_target[s][1:0] == 2'b00);
        assign d_ctl[s]        = d_branch[s] || d_jump[s] || d_jalr[s];
        // A branch or JALR takes a checkpoint (CKPT_RESTORE, G13); a JAL
        // does not, its target is known here.
        assign d_ckpt[s]       = CKPT && (d_branch[s] || d_jalr[s]) && !d_exc[s];
        // The next PC the instruction was fetched to be followed by, which
        // the ALU checks a branch or JALR against: a JAL's target, else
        // the prediction for a branch or JALR, else the fall-through.
        assign d_pnpc[s]       = d_jal_ok[s] ? d_jal_target[s] :
                                 (d_branch[s] || d_jalr[s]) ? r_fb_npc[s] : r_fb_pc[s] + 32'd4;
        // Decode redirect: a JAL fetch did not follow to its target, or a
        // non-control instruction fetch followed a (stale) taken guess.
        assign d_redir[s]      = d_jal_ok[s] ? (r_fb_npc[s] != d_jal_target[s])
                                             : (r_fb_pt[s] && !d_ctl[s]);
        assign d_redir_tgt[s]  = d_jal_ok[s] ? d_jal_target[s] : r_fb_pc[s] + 32'd4;
    end

    // =================================================================
    // Rename, ROB, stations, LSU (declarations)
    // =================================================================
    logic [1:0]          cdb_v;
    logic [1:0][PW-1:0]  cdb_tag;
    logic [1:0][31:0]    cdb_data;

    logic [1:0][PW-1:0] rn_ps1, rn_ps2, rn_pd_new, rn_pd_old;
    logic [1:0]         rn_rdy1, rn_rdy2;
    logic [RW:0]        rn_free_cnt;

    logic          rob_empty;
    logic [RW:0]   rob_free;
    logic [1:0][RW-1:0] rob_alloc_idx;
    logic [RW-1:0] rob_head_idx;

    // Head views: hx_*[0] is the head, hx_*[1] the entry behind it.  The
    // h_* names are slot 0's, for the single-slot commit, trap and CSR
    // logic.
    logic [1:0]          hx_valid, hx_done, hx_mispredict, hx_is_load, hx_is_store, hx_fence;
    logic [1:0][31:0]    hx_pc, hx_insn, hx_next_pc, hx_mem_addr, hx_mem_rdata, hx_rs1, hx_rs2;
    logic [1:0][3:0]     hx_exc;
    logic [1:0][4:0]     hx_rd;
    logic [1:0][PW-1:0]  hx_pd, hx_pd_old, hx_ps1;
    ser_e [1:0]          hx_ser;
    logic [1:0][STW-1:0] hx_stamp, hx_iss;
    logic [1:0]          hx_ptaken, hx_ckpt;
    logic [1:0][31:0]    hx_pnpc;

    logic          h_valid, h_done, h_mispredict, h_is_load, h_is_store, h_fence;
    logic [31:0]   h_pc, h_insn, h_next_pc, h_mem_addr, h_mem_rdata, h_rs1, h_rs2;
    logic [3:0]    h_exc;
    logic [4:0]    h_rd;
    logic [PW-1:0] h_pd, h_pd_old, h_ps1;
    ser_e          h_ser;
    assign h_valid      = hx_valid[0];
    assign h_done       = hx_done[0];
    assign h_mispredict = hx_mispredict[0];
    assign h_is_load    = hx_is_load[0];
    assign h_is_store   = hx_is_store[0];
    assign h_fence      = hx_fence[0];
    assign h_pc         = hx_pc[0];
    assign h_insn       = hx_insn[0];
    assign h_next_pc    = hx_next_pc[0];
    assign h_mem_addr   = hx_mem_addr[0];
    assign h_mem_rdata  = hx_mem_rdata[0];
    assign h_rs1        = hx_rs1[0];
    assign h_rs2        = hx_rs2[0];
    assign h_exc        = hx_exc[0];
    assign h_rd         = hx_rd[0];
    assign h_pd         = hx_pd[0];
    assign h_pd_old     = hx_pd_old[0];
    assign h_ps1        = hx_ps1[0];
    assign h_ser        = hx_ser[0];

    // Commit decisions
    logic        c_retire, c_commit, c_trap, c1_commit;
    logic [31:0] c_trap_cause, c_trap_tval;

    // The head A unit's view (A_EXT; all zero otherwise).  h_amo: the head
    // is an A op (one decode accepted, so not done at dispatch).
    logic        h_amo;
    logic        am_busy, am_done, am_exc_v, am_read, am_wrote;
    logic [3:0]  am_exc;
    logic [31:0] am_addr, am_rd, am_rs2, am_wd;
    logic        am_req_v;
    logic [3:0]  am_req_strb;
    logic        am_cdb1_claim;     // CDB1 is the A unit's next cycle
    logic [PW-1:0] am_ps2;
    logic        c_amo_go, c_amo_wb;
    // An A op in flight (dispatched, not yet out of the ROB; one at a time)
    // and its generation, toggled at each A op's dispatch (A_EXT).
    logic        am_inflight, am_gen;
    assign h_amo = A_EXT && h_valid && !h_done && (h_insn[6:0] == OPC_AMO);

    // =================================================================
    // Dispatch (two slots)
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
        logic [31:0] pnpc;          // the next PC fetch followed (stage 4)
        logic [CKW-1:0] ckpt;       // its checkpoint (branch / JALR)
    } alu_pay_t;

    typedef struct packed {
        logic [31:0] imm;
        logic [2:0]  funct3;
        logic        store;
        logic [SW:0] sq;
        logic        has_rd;
        logic [PW-1:0] pd;
        logic        a_blk;         // dispatched behind an A op (A_EXT) ...
        logic        a_gen;         // ... of this generation
    } ls_pay_t;

    localparam int ALU_PAY_W = $bits(alu_pay_t);
    localparam int LS_PAY_W  = $bits(ls_pay_t);

    logic          alu0_full, alu1_full, ls_full;
    logic [AEW:0]  alu0_free, alu1_free;
    logic          sq_full, sq_empty, sq_drained;
    logic [SW:0]   sq_tail;
    logic          r_ser_busy;
    logic          ck_full;
    logic [CKW-1:0] ck_alloc_id;

    // ALU station steering.  Slot 0: ALU0 or ALU1 by free space (M ops to
    // ALU1 only, the M unit sits behind it).  Slot 1: the same rule on the
    // free counts left after slot 0's choice, so a pair goes one to each
    // station, or both to one when the other is full (second insert port).
    // (Scalars per slot: slot 1 depends on slot 0, and a packed vector
    // would read to Verilator as a loop through itself.)
    logic [1:0] w_to_alu0, w_to_alu1;
    logic w_s0_alu0, w_s0_alu1, w_s1_alu0, w_s1_alu1;
    logic [AEW:0] w_f0, w_f1;
    assign w_s0_alu0 = d_to_alu[0] && !d_m[0] && !alu0_full &&
                       (alu1_full || (alu0_free >= alu1_free));
    assign w_s0_alu1 = d_to_alu[0] && !w_s0_alu0 && !alu1_full;
    assign w_f0 = alu0_free - (AEW+1)'(w_s0_alu0);
    assign w_f1 = alu1_free - (AEW+1)'(w_s0_alu1);
    assign w_s1_alu0 = d_to_alu[1] && !d_m[1] && (w_f0 != '0) &&
                       ((w_f1 == '0) || (w_f0 >= w_f1));
    assign w_s1_alu1 = d_to_alu[1] && !w_s1_alu0 && (w_f1 != '0);
    assign w_to_alu0 = {w_s1_alu0, w_s0_alu0};
    assign w_to_alu1 = {w_s1_alu1, w_s0_alu1};

    logic w_stall0, w_stall1, w_fire0, w_fire1;
    assign w_stall0   = (rob_free == '0) ||
                        (d_has_rd[0] && (rn_free_cnt == '0)) ||
                        (d_to_alu[0] && !w_s0_alu0 && !w_s0_alu1) ||
                        (d_mem[0] && ls_full) ||
                        (d_mem[0] && d_we[0] && sq_full) ||
                        (d_serial[0] && !rob_empty) ||
                        (d_ckpt[0] && ck_full) ||
                        (d_a[0] && am_inflight) ||
                        r_ser_busy;
    assign w_stall1   = (rob_free < (RW+1)'(2)) ||
                        (d_has_rd[1] &&
                         (rn_free_cnt < (RW+1)'(1) + (RW+1)'(d_has_rd[0]))) ||
                        (d_to_alu[1] && !w_s1_alu0 && !w_s1_alu1) ||
                        (d_mem[1] && (d_mem[0] || ls_full)) ||
                        (d_mem[1] && d_we[1] && sq_full) ||
                        (d_ckpt[1] && (d_ckpt[0] || ck_full)) ||
                        (d_a[1] && (d_a[0] || am_inflight)) ||
                        d_serial[1] || d_serial[0] || d_redir[0] ||
                        (d_jump[0] && !d_jal_ok[0]);
    assign w_fire0 = r_fb_v[0] && !w_stall0 && !w_flush && !w_rs_v;
    assign w_fire1 = (DISPATCH_W == 2) && w_fire0 && r_fb_v[1] && !w_stall1;
    assign w_fire  = {w_fire1, w_fire0};

    // A decode redirect from whichever slot it dispatches in (slot 1 never
    // dispatches behind a slot 0 that redirects).  A JAL the predictor
    // followed to its target redirects nothing, and the slot behind it
    // (its target) dispatches with it.
    assign w_dec_redirect = (w_fire0 && d_redir[0]) || (w_fire1 && d_redir[1]);
    assign w_dec_target   = (w_fire0 && d_redir[0]) ? d_redir_tgt[0] : d_redir_tgt[1];

    logic [1:0][PW-1:0] w_dsp_ps1, w_dsp_ps2;
    logic [1:0]         w_dsp_rdy1, w_dsp_rdy2;
    alu_pay_t [1:0]     w_alu_pay;
    ls_pay_t  [1:0]     w_ls_pay;
    for (genvar s = 0; s < 2; s++) begin : g_dsp
        assign w_dsp_ps1[s]  = d_uses1[s] ? rn_ps1[s] : '0;
        assign w_dsp_ps2[s]  = d_uses2[s] ? rn_ps2[s] : '0;
        assign w_dsp_rdy1[s] = !d_uses1[s] || rn_rdy1[s];
        assign w_dsp_rdy2[s] = !d_uses2[s] || rn_rdy2[s];
        assign w_alu_pay[s]  = '{pc: r_fb_pc[s], imm: d_imm[s], alu_op: d_alu_op[s],
                                 src_a_pc: d_src_a_pc[s], src_b_imm: d_src_b_imm[s],
                                 branch: d_branch[s], jump: d_jump[s], jalr: d_jalr[s],
                                 funct3: d_f3[s], m_op: d_m[s], has_rd: d_has_rd[s],
                                 pd: rn_pd_new[s], pnpc: d_pnpc[s], ckpt: ck_alloc_id};
        // Behind an A op: one in flight, or the A op dispatching in slot 0
        // beside this slot-1 memory op (whose generation it then is).
        logic w_behind_s0;
        assign w_behind_s0   = (s == 1) && d_a[0];
        assign w_ls_pay[s]   = '{imm: d_imm[s], funct3: d_f3[s], store: d_we[s], sq: sq_tail,
                                 has_rd: d_has_rd[s], pd: rn_pd_new[s],
                                 a_blk: A_EXT && (am_inflight || w_behind_s0),
                                 a_gen: w_behind_s0 ? !am_gen : am_gen};
    end

    // The LS insert: the pair's one memory operation, from either slot.
    logic w_ls_slot, w_ls_ins, w_sq_alloc;
    assign w_ls_slot  = !d_mem[0];
    assign w_ls_ins   = (w_fire0 && d_mem[0] && !d_exc[0]) ||
                        (w_fire1 && d_mem[1] && !d_exc[1]);
    assign w_sq_alloc = w_ls_ins && d_we[w_ls_slot];

    `ALWAYS_FF_RST(clk, w_aresetn,
        if (`RST_ASSERTED(w_aresetn)) begin
            r_ser_busy <= 1'b0;
        end else if (adv) begin
            if (w_flush || c_retire) r_ser_busy <= 1'b0;
            if (w_fire0 && d_serial[0]) r_ser_busy <= 1'b1;
        end
    )

    // ---- Checkpoints (CKPT_RESTORE, G13) ----------------------------------
    // A ring in program order: allocated at the tail when a branch or JALR
    // dispatches (one a cycle), freed at the head when it commits, and cut
    // back to the restoring branch's own checkpoint (which stays until the
    // branch commits) on a restore; a flush empties it.  The rename block
    // holds each checkpoint's map and free-list head, the ring the store-
    // buffer tail.  The ROB tail needs none: it returns to the branch's
    // own index + 1.
    logic [CKW:0]    r_ck_head, r_ck_tail;
    logic [SW:0]     r_ck_sq [NUM_CKPT];
    logic            w_ck_save, w_ck_slot;
    logic [1:0]      w_ck_pop;
    logic [CKW-1:0]  w_rs_ck;
    logic [RW-1:0]   w_rs_rob;
    logic [SW:0]     w_ck_sq_snap;
    logic [CKW-1:0]  w_rs_ck_dist;

    assign ck_full      = CKPT && ((r_ck_tail - r_ck_head) == (CKW+1)'(NUM_CKPT));
    assign ck_alloc_id  = r_ck_tail[CKW-1:0];
    assign w_ck_save    = (w_fire0 && d_ckpt[0]) || (w_fire1 && d_ckpt[1]);
    assign w_ck_slot    = !(w_fire0 && d_ckpt[0]);
    // The store-buffer tail after the checkpointing slot: a store in slot 0
    // is older than a slot-1 branch (the pair has at most one).
    assign w_ck_sq_snap = sq_tail + (SW+1)'(w_sq_alloc && (w_ls_slot == 1'b0));
    assign w_rs_ck_dist = w_rs_ck - r_ck_head[CKW-1:0];

    `ALWAYS_FF_RST(clk, w_aresetn,
        if (`RST_ASSERTED(w_aresetn)) begin
            r_ck_head <= '0;
            r_ck_tail <= '0;
        end else if (adv && CKPT) begin
            r_ck_head <= r_ck_head + (CKW+1)'(w_ck_pop[0]) + (CKW+1)'(w_ck_pop[1]);
            if (w_flush)     r_ck_tail <= r_ck_head + (CKW+1)'(w_ck_pop[0]) + (CKW+1)'(w_ck_pop[1]);
            else if (w_rs_v) r_ck_tail <= r_ck_head + {1'b0, w_rs_ck_dist} + 1'b1;
            else if (w_ck_save) r_ck_tail <= r_ck_tail + 1'b1;
        end
    )
    always_ff @(posedge clk) begin
        if (adv && w_ck_save && !w_flush) r_ck_sq[ck_alloc_id] <= w_ck_sq_snap;
    end

    logic [1:0]          cm_alloc;
    logic [1:0][4:0]     cm_rd;
    assign cm_alloc = {c1_commit && (hx_rd[1] != 5'd0), c_commit && (hx_rd[0] != 5'd0)};
    assign cm_rd    = hx_rd;

    gyrfalcon_rename #(
        .NUM_PREGS   (NUM_PREGS),
        .ROB_ENTRIES (ROB_ENTRIES),
        .CKPT_EN     (CKPT),
        .NUM_CKPT    (NUM_CKPT)
    ) u_rename (
        .clk           (clk),
        .rst_n         (w_aresetn),
        .adv           (adv),
        .flush         (w_flush),
        .rs1           (d_rs1),
        .rs2           (d_rs2),
        .rd            (d_rd),
        .has_rd        (d_has_rd),
        .ps1           (rn_ps1),
        .ps2           (rn_ps2),
        .rdy1          (rn_rdy1),
        .rdy2          (rn_rdy2),
        .pd_new        (rn_pd_new),
        .pd_old        (rn_pd_old),
        .free_cnt      (rn_free_cnt),
        .alloc         (w_fire & d_has_rd),
        .cdb_valid     (cdb_v),
        .cdb_tag       (cdb_tag),
        .commit_alloc  (cm_alloc),
        .commit_rd     (cm_rd),
        .commit_pd     (hx_pd),
        .commit_pd_old (hx_pd_old),
        .ckpt_save     (w_ck_save),
        .ckpt_slot     (w_ck_slot),
        .ckpt_id       (ck_alloc_id),
        .restore       (w_rs_v),
        .restore_id    (w_rs_ck)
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

    // G19 observation: a free-running cycle count (dispatch stamps) and the
    // issue sequence (stamped at each station select).
    logic [STW-1:0]        r_cycle, r_iss_seq;
    logic [2:0]            iss_v;
    logic [2:0][RW-1:0]    iss_idx;
    logic [2:0][STW-1:0]   iss_seq;

    logic [1:0][31:0]      w_alloc_npc;
    logic [1:0][4:0]       w_alloc_rd;
    logic [1:0][PW-1:0]    w_alloc_pd;
    logic [1:0]            w_alloc_done, w_alloc_ld, w_alloc_st;
    for (genvar s = 0; s < 2; s++) begin : g_alloc
        assign w_alloc_npc[s]  = d_pnpc[s];
        assign w_alloc_rd[s]   = d_has_rd[s] ? d_rd[s] : 5'd0;
        assign w_alloc_pd[s]   = d_has_rd[s] ? rn_pd_new[s] : '0;
        assign w_alloc_done[s] = d_exc[s] || d_fence[s];
        assign w_alloc_ld[s]   = d_mem[s] && !d_we[s] && !d_exc[s];
        assign w_alloc_st[s]   = d_mem[s] && d_we[s] && !d_exc[s];
    end

    gyrfalcon_rob #(
        .ROB_ENTRIES (ROB_ENTRIES),
        .PW          (PW),
        .STW         (STW)
    ) u_rob (
        .clk             (clk),
        .rst_n           (w_aresetn),
        .adv             (adv),
        .flush           (w_flush),
        .alloc           (w_fire),
        .alloc_pc        (r_fb_pc),
        .alloc_insn      (r_fb_insn),
        .alloc_next_pc   (w_alloc_npc),
        .alloc_done      (w_alloc_done),
        .alloc_exc       (d_halt),
        .alloc_rd        (w_alloc_rd),
        .alloc_pd        (w_alloc_pd),
        .alloc_pd_old    (rn_pd_old),
        .alloc_ps1       (w_dsp_ps1),
        .alloc_is_load   (w_alloc_ld),
        .alloc_is_store  (w_alloc_st),
        .alloc_fence     (d_fence),
        .alloc_ser       (d_ser),
        .alloc_stamp     (r_cycle),
        .alloc_pred_taken(r_fb_pt),
        .alloc_pred_npc  (r_fb_npc),
        .alloc_ckpt      (d_ckpt),
        .restore_valid   (w_rs_v),
        .restore_idx     (w_rs_rob),
        .alloc_idx       (rob_alloc_idx),
        .free_cnt        (rob_free),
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
        .iss_valid       (iss_v),
        .iss_idx         (iss_idx),
        .iss_seq         (iss_seq),
        .head_valid      (hx_valid),
        .head_done       (hx_done),
        .head_pc         (hx_pc),
        .head_insn       (hx_insn),
        .head_next_pc    (hx_next_pc),
        .head_mispredict (hx_mispredict),
        .head_exc        (hx_exc),
        .head_rd         (hx_rd),
        .head_pd         (hx_pd),
        .head_pd_old     (hx_pd_old),
        .head_ps1        (hx_ps1),
        .head_is_load    (hx_is_load),
        .head_is_store   (hx_is_store),
        .head_fence      (hx_fence),
        .head_ser        (hx_ser),
        .head_mem_addr   (hx_mem_addr),
        .head_mem_rdata  (hx_mem_rdata),
        .head_rs1        (hx_rs1),
        .head_rs2        (hx_rs2),
        .head_stamp      (hx_stamp),
        .head_iss        (hx_iss),
        .head_pred_taken (hx_ptaken),
        .head_pred_npc   (hx_pnpc),
        .head_ckpt       (hx_ckpt),
        .retire_cnt      ({1'b0, c_retire} + {1'b0, c1_commit})
    );

    // ---- PRF read ports -------------------------------------------------
    // 0/1 ALU0 src1/src2, 2/3 ALU1, 4/5 LS, 6 the head's rd (RVFI), 7 the
    // head CSR op's rs1, 8 the commit slot 1's rd (RVFI).
    localparam int NR = 9;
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

    // An instruction younger than the restoring branch (by ROB age from the
    // head): what a CKPT_RESTORE restore kills.
    function automatic logic rs_kill(input logic [RW-1:0] r);
        return w_rs_v && ((r - rob_head_idx) > (w_rs_rob - rob_head_idx));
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
            .kill_valid    (w_rs_v),
            .kill_rob      (w_rs_rob),
            .ins_valid     (w_fire & ((u == 0) ? w_to_alu0 : w_to_alu1)),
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
                else if (!p.m_op)                   w_elig[e] = !lsu_cdb1_claim && !am_cdb1_claim;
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
                else if (!w_hold) r_x_valid <= as_sel_v[u] && !rs_kill(as_sel_rob[u]);
                else              r_x_valid <= r_x_valid && !rs_kill(r_x_rob);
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
        logic        o_mis, o_mispredict, o_wen, o_resolve;
        assign o_result     = w_result;
        assign o_next_pc    = w_next_pc;
        assign o_mis        = w_misalign;
        // Checked against the next PC fetch followed: a branch or JALR's
        // prediction, else the fall-through.  A JAL's was its target (the
        // decode redirect saw to that); a misaligned JAL traps, so its next
        // PC does not matter.
        assign o_mispredict = !r_x_pay.jump && (w_next_pc != r_x_pay.pnpc);
        assign o_wen        = r_x_valid && r_x_pay.has_rd && !r_x_pay.m_op && !w_hold;
        // A mispredicted branch or JALR completing this cycle (a misaligned
        // target traps at the head instead).  ALU1's ALU op never shares a
        // cycle with a load writeback (eligibility), so it always completes.
        assign o_resolve    = CKPT && r_x_valid && !w_hold && !r_x_pay.m_op &&
                              (r_x_pay.branch || r_x_pay.jalr) && o_mispredict && !w_misalign;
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
        else if (adv)                 r_m2_valid <= x1_mul && !w_flush && !rs_kill(g_alu[1].r_x_rob);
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
        .start   (adv && x1_mdu && !w_flush && !rs_kill(g_alu[1].r_x_rob)),
        .cancel  (adv && (w_flush || (!mdu_idle && rs_kill(r_md_rob)))),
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
    logic [RS_LS_ENTRIES-1:0]                ls_ent_valid, ls_elig, lsu_elig, ls_a_blk;
    logic [RS_LS_ENTRIES-1:0]                ls_a_old;   // observation (TB)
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
            // A load behind the A op in flight waits until it leaves the ROB.
            ls_a_blk[e]     = A_EXT && p.a_blk && !p.store && am_inflight && (p.a_gen == am_gen);
            // A load marked behind an earlier A op, waiting while a later one
            // is in flight: the case the generation bit keeps from deadlock.
            ls_a_old[e]     = A_EXT && p.a_blk && !p.store && am_inflight && (p.a_gen != am_gen);
        end
    end
    assign ls_sel_p = ls_pay_t'(ls_sel_pay);
    assign ls_elig  = lsu_elig & ~ls_a_blk;
    // The A tag is read in the station (ls_a_blk), not after select.
    logic w_unused_ls_a;
    assign w_unused_ls_a = &{1'b0, ls_sel_p.a_blk, ls_sel_p.a_gen, ls_a_old};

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
        .kill_valid    (w_rs_v),
        .kill_rob      (w_rs_rob),
        .ins_valid     ({1'b0, w_ls_ins}),
        .ins_ps1       ({PW'(0), w_dsp_ps1[w_ls_slot]}),
        .ins_ps2       ({PW'(0), w_dsp_ps2[w_ls_slot]}),
        .ins_rdy1      ({1'b0, w_dsp_rdy1[w_ls_slot]}),
        .ins_rdy2      ({1'b0, w_dsp_rdy2[w_ls_slot]}),
        .ins_rob       ({RW'(0), rob_alloc_idx[w_ls_slot]}),
        .ins_pay       ({LS_PAY_W'(0), w_ls_pay[w_ls_slot]}),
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

    // ---- G19 stamps -------------------------------------------------------
    assign iss_v      = {ls_sel_v, as_sel_v[1], as_sel_v[0]};
    assign iss_idx    = {ls_sel_rob, as_sel_rob[1], as_sel_rob[0]};
    assign iss_seq[0] = r_iss_seq;
    assign iss_seq[1] = r_iss_seq + STW'(iss_v[0]);
    assign iss_seq[2] = r_iss_seq + STW'(iss_v[0]) + STW'(iss_v[1]);
    `ALWAYS_FF_RST(clk, w_aresetn,
        if (`RST_ASSERTED(w_aresetn)) begin
            r_cycle   <= '0;
            r_iss_seq <= '0;
        end else begin
            r_cycle <= r_cycle + 1'b1;
            if (adv) r_iss_seq <= r_iss_seq + STW'(iss_v[0]) + STW'(iss_v[1]) + STW'(iss_v[2]);
        end
    )

    logic          ca_valid;
    logic [RW-1:0] ca_rob;
    logic [3:0]    ca_exc;
    logic [31:0]   ca_addr, ca_rs1, ca_rs2;
    logic          cb_valid, cb_wen;
    logic [3:0]    cb_exc;
    logic [PW-1:0] cb_pd;
    logic [31:0]   cb_data, cb_addr, cb_word, cb_rs1;
    logic [RW-1:0] cb_rob;

    // The data port.  CACHE_EN = 1: the wrapper's valid / ready and
    // response.  CACHE_EN = 0: every request is taken (the TB memory reads
    // it under the same adv) and answered the next cycle from the
    // registered read, which r_dacc marks.
    logic        lsu_dreq_v, lsu_dready, lsu_drsp_v, lsu_drsp_err;
    logic        lsu_a_hold, lsu_uc_busy, lsu_port_idle;
    logic        r_dacc;
    assign lsu_dready   = CACHE_EN ? dmem_ready : 1'b1;
    assign lsu_drsp_v   = CACHE_EN ? dmem_rvalid : r_dacc;
    assign lsu_drsp_err = CACHE_EN && dmem_rerr;
    // The head A unit (A_EXT) presents its accesses only while the LSU is
    // idle (drained, nothing in flight), so the port is one or the other.
    logic [31:0] lsu_daddr, lsu_dwdata;
    logic [3:0]  lsu_dwstrb;
    assign dmem_req     = (lsu_dreq_v || am_req_v) && adv;
    assign dmem_addr    = am_req_v ? {am_addr[31:2], 2'b00} : lsu_daddr;
    assign dmem_wstrb   = am_req_v ? am_req_strb : lsu_dwstrb;
    assign dmem_wdata   = am_req_v ? am_wd : lsu_dwdata;
    `ALWAYS_FF_RST(clk, w_aresetn,
        if (`RST_ASSERTED(w_aresetn)) r_dacc <= 1'b0;
        else if (adv)                 r_dacc <= lsu_dreq_v;
    )

    gyrfalcon_lsu #(
        .SB_ENTRIES (SB_ENTRIES),
        .RS_ENTRIES (RS_LS_ENTRIES),
        .PW         (PW),
        .RW         (RW),
        .CACHE_EN   (CACHE_EN),
        .UC_BASE    (UC_BASE),
        .UC_MASK    (UC_MASK)
    ) u_lsu (
        .clk              (clk),
        .rst_n            (w_aresetn),
        .adv              (adv),
        .flush            (w_flush),
        .kill_valid       (w_rs_v),
        .kill_rob         (w_rs_rob),
        .kill_sq_tail     (r_ck_sq[w_rs_ck]),
        .rob_head         (rob_head_idx),
        .sq_alloc         (w_sq_alloc),
        .sq_tail          (sq_tail),
        .sq_full          (sq_full),
        .sq_empty         (sq_empty),
        .sq_drained       (sq_drained),
        .sq_commit        ({1'b0, c_commit && h_is_store} + {1'b0, c1_commit && hx_is_store[1]}),
        .ls_ent_valid     (ls_ent_valid),
        .ls_ent_store     (ls_ent_store),
        .ls_ent_sq        (ls_ent_sq),
        .ls_elig          (lsu_elig),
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
        .a_hold           (lsu_a_hold),
        .uc_busy          (lsu_uc_busy),
        .port_idle        (lsu_port_idle),
        .ca_valid         (ca_valid),
        .ca_rob           (ca_rob),
        .ca_exc           (ca_exc),
        .ca_addr          (ca_addr),
        .ca_rs1           (ca_rs1),
        .ca_rs2           (ca_rs2),
        .cb_valid         (cb_valid),
        .cb_wen           (cb_wen),
        .cb_exc           (cb_exc),
        .cb_pd            (cb_pd),
        .cb_data          (cb_data),
        .cb_rob           (cb_rob),
        .cb_addr          (cb_addr),
        .cb_word          (cb_word),
        .cb_rs1           (cb_rs1),
        .dreq_valid       (lsu_dreq_v),
        .dreq_ready       (lsu_dready),
        .dreq_addr        (lsu_daddr),
        .dreq_wstrb       (lsu_dwstrb),
        .dreq_wdata       (lsu_dwdata),
        .drsp_valid       (lsu_drsp_v),
        .drsp_rdata       (dmem_rdata),
        .drsp_err         (lsu_drsp_err)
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
    // Port 8 is commit slot 1's rd, except behind an A op at the head
    // (nothing commits in slot 1 then): the A op's rs2.
    assign prf_raddr[8] = h_amo ? am_ps2 : hx_pd[1];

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

    // fence.i's cache sequence (CACHE_EN): requested once every committed
    // store is in memory (drained and answered); it commits on fencei_done.
    logic w_fi_req;
    assign w_fi_req   = CACHE_EN && h_valid && (h_ser == SER_FENCEI) && sq_drained && lsu_port_idle;
    assign fencei_req = w_fi_req;

    // Not interrupted: an uncached load in flight (it is the head, and its
    // read cannot be undone), or fence.i once its sequence has started.
    // Nor an A op once the head A unit has started (A_EXT).
    assign c_irq      = h_valid && csr_irq_pending && !lsu_uc_busy && !w_fi_req && !am_busy;
    assign c_exc_code = hc_ill ? EXC_ILL : am_exc_v ? am_exc : h_exc;
    assign c_exc      = h_valid && !c_irq &&
                        ((h_done && (h_exc != EXC_NONE)) || hc_ill || am_exc_v);
    assign c_ser_go   = h_valid && !c_irq && !c_exc && (h_ser != SER_NONE) &&
                        ((h_ser != SER_FENCEI) || (sq_drained && (!CACHE_EN || fencei_done)));
    assign c_fence_go = h_valid && !c_irq && !c_exc && h_done && h_fence && sq_drained;
    assign c_normal   = h_valid && !c_irq && !c_exc && h_done && !h_fence &&
                        (h_ser == SER_NONE);

    assign c_amo_go = am_done && !am_exc_v && !c_irq;
    assign c_amo_wb = c_amo_go && (h_rd != 5'd0);

    assign c_trap   = c_irq || c_exc;
    assign c_commit = c_ser_go || c_fence_go || c_normal || c_amo_go;
    assign c_retire = c_trap || c_commit;

    // Slot 1: behind a normal slot-0 commit that is not a mispredict, a
    // plain done instruction (Micro Architect decision 2026-11-29: traps, serializing
    // instructions and fences stay slot-0 only).  A mispredict in slot 1
    // waits for the head under FLUSH_RESTART (it flushes there); under
    // CKPT_RESTORE it was repaired when it resolved and commits like any
    // other.  Behind a slot-0 mispredict, slot 1 waits a cycle only under
    // FLUSH_RESTART or the registered restore (RESTORE_REG = 1), where it can
    // be a wrong-path instruction not yet removed.  The predictor trains one control-flow
    // instruction a cycle, so slot 1 also waits behind one in slot 0.
    logic [1:0] c_trains;
    for (genvar k = 0; k < 2; k++) begin : g_trains
        assign c_trains[k] = (hx_insn[k][6:0] == OPC_BRANCH) || (hx_insn[k][6:0] == OPC_JALR) ||
                             (hx_insn[k][6:0] == OPC_JAL) || hx_ptaken[k];
    end
    assign c1_commit = (COMMIT_W == 2) && c_normal && !(h_mispredict && (!CKPT || RESTORE_REG)) &&
                       hx_valid[1] && hx_done[1] && (hx_exc[1] == EXC_NONE) &&
                       !hx_fence[1] && (hx_ser[1] == SER_NONE) &&
                       (CKPT || !hx_mispredict[1]) && !(BP_EN && c_trains[0] && c_trains[1]);
    assign c_mret   = c_ser_go && (h_ser == SER_MRET);
    assign c_fencei = c_ser_go && (h_ser == SER_FENCEI);
    assign c_csr_wb = c_ser_go && (h_ser == SER_CSR) && (h_rd != 5'd0);

    assign w_flush = c_trap || c_mret || c_fencei || (!CKPT && c_normal && h_mispredict);

    // ---- Predictor training at commit (G12) --------------------------------
    // The first committing instruction that trains: a branch, JAL or JALR,
    // or anything fetch predicted taken (a stale entry, which the update
    // clears).  "Taken" is the committed next PC leaving the fall-through.
    logic       bp_u1;
    logic [6:0] bp_opc;
    assign bp_u1         = !(c_normal && c_trains[0]);
    assign bp_upd_v      = BP_EN && adv && ((c_normal && c_trains[0]) || (c1_commit && c_trains[1]));
    assign bp_opc        = hx_insn[bp_u1][6:0];
    assign bp_upd_pc     = hx_pc[bp_u1];
    assign bp_upd_cond   = (bp_opc == OPC_BRANCH);
    assign bp_upd_uncond = (bp_opc == OPC_JALR) || (bp_opc == OPC_JAL);
    assign bp_upd_taken  = bp_upd_uncond || (hx_next_pc[bp_u1] != hx_pc[bp_u1] + 32'd4);
    assign bp_upd_target = hx_next_pc[bp_u1];
    assign bp_upd_pt     = hx_ptaken[bp_u1];

    // ---- Checkpoint pops (a checkpointed branch commits) --------------------
    assign w_ck_pop = {c1_commit && hx_ckpt[1], c_commit && hx_ckpt[0]};

    // ---- The restore (CKPT_RESTORE) ----------------------------------------
    // The older of the two ALUs' mispredicts this cycle.
    logic          w_res_v;
    logic [RW-1:0] w_res_rob;
    logic [CKW-1:0] w_res_ck;
    logic [31:0]   w_res_tgt;
    logic          w_res_pick1;
    assign w_res_pick1 = g_alu[1].o_resolve &&
                         (!g_alu[0].o_resolve ||
                          ((g_alu[1].r_x_rob - rob_head_idx) < (g_alu[0].r_x_rob - rob_head_idx)));
    assign w_res_v   = g_alu[0].o_resolve || g_alu[1].o_resolve;
    assign w_res_rob = w_res_pick1 ? g_alu[1].r_x_rob     : g_alu[0].r_x_rob;
    assign w_res_ck  = w_res_pick1 ? g_alu[1].r_x_pay.ckpt : g_alu[0].r_x_pay.ckpt;
    assign w_res_tgt = w_res_pick1 ? g_alu[1].o_next_pc   : g_alu[0].o_next_pc;

    if (CKPT && RESTORE_REG) begin : g_rs_reg
        // The variant: restore from a registered mispredict, one cycle
        // after it resolves, off the ALU's resolve path (lost the G22
        // A/B).  A mispredict younger than the one restoring this cycle is
        // on its wrong path and is dropped; an older one restores next.
        logic          r_mp_v;
        logic [RW-1:0] r_mp_rob;
        logic [CKW-1:0] r_mp_ck;
        logic [31:0]   r_mp_tgt;
        logic          w_take;
        assign w_take = w_res_v && !rs_kill(w_res_rob);
        `ALWAYS_FF_RST(clk, w_aresetn,
            if (`RST_ASSERTED(w_aresetn)) r_mp_v <= 1'b0;
            else if (adv)                 r_mp_v <= w_take && !w_flush;
        )
        always_ff @(posedge clk) begin
            if (adv && w_take) begin
                r_mp_rob <= w_res_rob;
                r_mp_ck  <= w_res_ck;
                r_mp_tgt <= w_res_tgt;
            end
        end
        assign w_rs_v   = r_mp_v && !w_flush;
        assign w_rs_rob = r_mp_rob;
        assign w_rs_ck  = r_mp_ck;
        assign w_rs_tgt = r_mp_tgt;
    end else if (CKPT) begin : g_rs_same
        // The default (G22): restore in the cycle the mispredict resolves.
        assign w_rs_v   = w_res_v && !w_flush;
        assign w_rs_rob = w_res_rob;
        assign w_rs_ck  = w_res_ck;
        assign w_rs_tgt = w_res_tgt;
    end else begin : g_rs_none
        assign w_rs_v   = 1'b0;
        assign w_rs_rob = '0;
        assign w_rs_ck  = '0;
        assign w_rs_tgt = '0;
        logic w_unused_rs;
        assign w_unused_rs = &{1'b0, w_res_v, w_res_rob, w_res_ck, w_res_tgt};
    end
    assign w_redirect_pc = c_trap ? csr_mtvec :
                           c_mret ? csr_mepc  :
                           c_fencei ? h_pc + 32'd4 : h_next_pc;

    // The faulting address: the LSU's, or the head A unit's.
    logic [31:0] w_h_maddr;
    assign w_h_maddr = h_amo ? am_addr : h_mem_addr;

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
                    c_trap_tval  = w_h_maddr;
                end
                EXC_SALIGN: begin
                    c_trap_cause = {1'b0, MCAUSE_SALIGN};
                    c_trap_tval  = w_h_maddr;
                end
                EXC_IFAULT: begin
                    c_trap_cause = {1'b0, MCAUSE_IFAULT};
                    c_trap_tval  = h_pc;
                end
                EXC_LFAULT: begin
                    c_trap_cause = {1'b0, MCAUSE_LFAULT};
                    c_trap_tval  = w_h_maddr;
                end
                EXC_SFAULT: begin
                    c_trap_cause = {1'b0, MCAUSE_SFAULT};
                    c_trap_tval  = w_h_maddr;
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
        .A_EXT     (A_EXT),
        .BUSERR_EN (CACHE_EN)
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
        .irq_buserr   (CACHE_EN && irq_buserr),
        .buserr_info  (CACHE_EN ? buserr_info : 32'd0),
        .buserr_clear (buserr_clear),
        .mtvec        (csr_mtvec),
        .mepc         (csr_mepc),
        .irq_pending  (csr_irq_pending),
        .irq_cause    (csr_irq_cause)
    );

    // =================================================================
    // Head A unit (A_EXT, stage 6, PRD §4.9, G20)
    // =================================================================
    // The A op at the head, once every committed store has drained and the
    // data port is idle (the LSU then has nothing to present: everything
    // older committed, a younger load is held until the A op leaves, a
    // younger store only writes its buffer entry).  One A op is in flight at
    // a time (r_inflight, from dispatch until it leaves the ROB: commit, a
    // flush, or a restore that kills it); r_gen marks the loads behind it
    // (toggled at each A dispatch, back when a restore kills one).
    // At the start the operands come from the
    // PRF (rs1 on port 7, rs2 on port 8 by the tag latched at dispatch) and
    // the checks run: misaligned -> the fault, no access; an SC without the
    // reservation -> rd = 1, no access.  Then a read (LR, AMO) and a write
    // (a successful SC, AMO), each presented until the port takes it and
    // held until its response (the cacheless port answers the next cycle).
    // DONE claims CDB1 for the next cycle (ALU1 then selects no ALU op;
    // the LSU has no load: older ones committed, younger ones held), then
    // commits writing rd there (or traps at once, writing nothing).
    if (A_EXT) begin : g_amo
        typedef enum logic [1:0] {
            AM_IDLE = 2'd0,
            AM_RD   = 2'd1,
            AM_WR   = 2'd2,
            AM_DONE = 2'd3
        } am_st_e;

        am_st_e        r_st;
        logic          r_acc;          // the request was taken; its response is due
        logic          r_read, r_wrote;
        logic          r_resv_v;       // the reservation (G20: one word)
        logic [29:0]   r_resv;
        logic [31:0]   r_addr, r_rs2, r_rd, r_wd;
        logic [3:0]    r_exc;
        logic [PW-1:0] r_ps2;
        logic          r_inflight, r_gen;
        logic          r_wbok;         // DONE: CDB1 was claimed, it is ours now
        logic [RW-1:0] r_arob;         // the A op in flight's ROB index
        logic          w_a_fire, w_a_slot, w_a_kill;
        assign w_a_fire = (w_fire0 && d_a[0]) || (w_fire1 && d_a[1]);
        assign w_a_slot = !(w_fire0 && d_a[0]);
        // Removed before it executed: a flush from an older instruction, or
        // a restore to an older branch (observation: a wrong-path A op).
        assign w_a_kill = r_inflight && !(c_trap && h_amo) &&
                          (w_flush || (w_rs_v && rs_kill(r_arob)));
        logic w_unused_kill;            // read by the TB's event counters only
        assign w_unused_kill = &{1'b0, w_a_kill};

        logic [4:0]  w_f5;
        logic        w_lr, w_sc, w_mis, w_sc_ok, w_start, w_take, w_rsp, w_err;
        logic [31:0] w_a, w_b, w_old, w_new;
        assign w_f5    = h_insn[31:27];
        assign w_lr    = (w_f5 == 5'b00010);
        assign w_sc    = (w_f5 == 5'b00011);
        assign w_a     = prf_rdata[7];
        assign w_b     = prf_rdata[8];
        assign w_mis   = (w_a[1:0] != 2'b00);
        assign w_sc_ok = r_resv_v && (r_resv == w_a[31:2]);
        assign w_start = h_amo && (r_st == AM_IDLE) && sq_drained && lsu_port_idle && !c_irq;
        assign am_req_v    = ((r_st == AM_RD) || (r_st == AM_WR)) && !r_acc;
        assign am_req_strb = (r_st == AM_WR) ? 4'b1111 : 4'b0000;
        assign w_take  = am_req_v && (CACHE_EN ? dmem_ready : 1'b1);
        assign w_rsp   = r_acc && (CACHE_EN ? dmem_rvalid : 1'b1);
        assign w_err   = CACHE_EN && dmem_rerr;
        assign w_old   = dmem_rdata;

        // The AMO's new value from the word read and rs2.
        always_comb begin
            unique case (w_f5)
                5'b00001: w_new = r_rs2;                                          // swap
                5'b00100: w_new = w_old ^ r_rs2;                                  // xor
                5'b01100: w_new = w_old & r_rs2;                                  // and
                5'b01000: w_new = w_old | r_rs2;                                  // or
                5'b10000: w_new = ($signed(w_old) < $signed(r_rs2)) ? w_old : r_rs2;  // min
                5'b10100: w_new = ($signed(w_old) < $signed(r_rs2)) ? r_rs2 : w_old;  // max
                5'b11000: w_new = (w_old < r_rs2) ? w_old : r_rs2;                // minu
                5'b11100: w_new = (w_old < r_rs2) ? r_rs2 : w_old;                // maxu
                default:  w_new = w_old + r_rs2;                                  // add
            endcase
        end

        `ALWAYS_FF_RST(clk, w_aresetn,
            if (`RST_ASSERTED(w_aresetn)) begin
                r_st       <= AM_IDLE;
                r_acc      <= 1'b0;
                r_resv_v   <= 1'b0;
                r_inflight <= 1'b0;
                r_gen      <= 1'b0;
                r_wbok     <= 1'b0;
            end else if (adv) begin
                r_wbok <= am_cdb1_claim && !w_flush;
                // In flight: set at dispatch (never in a flush or restore
                // cycle), cleared when it leaves (commit, any flush, a
                // restore that kills it).
                if (w_flush || c_amo_go || (w_rs_v && rs_kill(r_arob))) r_inflight <= 1'b0;
                else if (w_a_fire)                                       r_inflight <= 1'b1;
                // The generation counts the A ops that survive dispatch:
                // toggled at a dispatch, toggled back when a restore kills
                // the A op in flight.  A load held behind A op k can then be
                // held again only by A op k + 2, and k + 1 (younger than the
                // load) commits only after the load does.  Without the undo
                // a killed A op and the next one toggled the bit back and a
                // waiting older load was held by a younger A op: deadlock
                // (stream seed 38697001, 2026-12-01).  A flush removes every
                // load, so it needs nothing.
                if (w_a_fire || (w_rs_v && r_inflight && rs_kill(r_arob))) r_gen <= !r_gen;
                if (w_flush) begin
                    r_st  <= AM_IDLE;
                    r_acc <= 1'b0;
                end else begin
                    if (w_start) begin
                        if (w_mis)                r_st <= AM_DONE;
                        else if (w_sc && !w_sc_ok) r_st <= AM_DONE;
                        else if (w_sc)            r_st <= AM_WR;
                        else                      r_st <= AM_RD;
                    end
                    if (w_take) r_acc <= 1'b1;
                    if (w_rsp) begin
                        r_acc <= 1'b0;
                        r_st  <= ((r_st == AM_RD) && !w_err && !w_lr) ? AM_WR : AM_DONE;
                    end
                    if (c_amo_go) r_st <= AM_IDLE;
                end
                // The reservation: any SC clears it, a successful LR sets it,
                // a trap (interrupts included) or mret clears it.
                if (w_start && w_sc) r_resv_v <= 1'b0;
                if (w_rsp && (r_st == AM_RD) && w_lr && !w_err) r_resv_v <= 1'b1;
                if (c_trap || c_mret) r_resv_v <= 1'b0;
            end
        )

        always_ff @(posedge clk) begin
            if (adv) begin
                if (w_a_fire) begin
                    r_ps2  <= w_dsp_ps2[w_a_slot];
                    r_arob <= rob_alloc_idx[w_a_slot];
                end
                if (w_start) begin
                    r_addr  <= w_a;
                    r_rs2   <= w_b;
                    r_wd    <= w_b;
                    r_rd    <= 32'd1;          // SC failure; replaced otherwise
                    r_read  <= 1'b0;
                    r_wrote <= 1'b0;
                    r_exc   <= !w_mis ? EXC_NONE : (w_lr ? EXC_LALIGN : EXC_SALIGN);
                end
                if (w_rsp && (r_st == AM_RD)) begin
                    if (w_err) begin
                        r_exc <= w_lr ? EXC_LFAULT : EXC_SFAULT;
                    end else begin
                        r_rd   <= w_old;
                        r_wd   <= w_new;
                        r_read <= 1'b1;
                    end
                    if (w_lr && !w_err) r_resv <= r_addr[31:2];
                end
                if (w_rsp && (r_st == AM_WR)) begin
                    r_wrote <= 1'b1;
                    if (w_sc) r_rd <= 32'd0;
                end
            end
        end

        assign am_busy  = (r_st != AM_IDLE);
        assign am_cdb1_claim = (r_st == AM_DONE) && (r_exc == EXC_NONE) && !r_wbok;
        assign am_done  = h_amo && (r_st == AM_DONE) && (r_wbok || (r_exc != EXC_NONE));
        assign am_exc_v = am_done && (r_exc != EXC_NONE);
        assign am_exc   = r_exc;
        assign am_addr  = r_addr;
        assign am_rd    = r_rd;
        assign am_rs2   = r_rs2;
        assign am_wd    = r_wd;
        assign am_read  = r_read;
        assign am_wrote = r_wrote;
        assign am_ps2   = r_ps2;
        assign am_inflight = r_inflight;
        assign am_gen      = r_gen;
    end else begin : g_no_amo
        assign am_busy     = 1'b0;
        assign am_done     = 1'b0;
        assign am_exc_v    = 1'b0;
        assign am_exc      = EXC_NONE;
        assign am_addr     = '0;
        assign am_rd       = '0;
        assign am_rs2      = '0;
        assign am_wd       = '0;
        assign am_read     = 1'b0;
        assign am_wrote    = 1'b0;
        assign am_ps2      = '0;
        assign am_inflight = 1'b0;
        assign am_gen      = 1'b0;
        assign am_req_v    = 1'b0;
        assign am_req_strb = 4'b0000;
        assign am_cdb1_claim = 1'b0;
    end

    // =================================================================
    // CDBs and completion ports
    // =================================================================
    // CDB0: the head CSR unit's rd (nothing else is in flight behind a
    // serializing instruction), else an M result, else ALU0 (held while
    // an M result has the bus).  CDB1: ALU1 or the load writeback.
    assign cdb_v[0]    = c_csr_wb || (m_out_v ? m_has_rd : g_alu[0].o_wen);
    assign cdb_tag[0]  = c_csr_wb ? h_pd : m_out_v ? m_pd : g_alu[0].r_x_pay.pd;
    assign cdb_data[0] = c_csr_wb ? hc_rdata : m_out_v ? m_data : g_alu[0].o_result;
    // CDB1: the head A unit's rd in the cycle it claimed (A_EXT), else the
    // load writeback, else ALU1.
    assign cdb_v[1]    = c_amo_wb || g_alu[1].o_wen || cb_wen;
    assign cdb_tag[1]  = c_amo_wb ? h_pd : cb_wen ? cb_pd : g_alu[1].r_x_pay.pd;
    assign cdb_data[1] = c_amo_wb ? am_rd : cb_wen ? cb_data : g_alu[1].o_result;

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
            cmp_exc[1]        = cb_exc;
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
    // RVFI (commit), NRET = COMMIT_W, slot 0 older
    // =================================================================
    logic [63:0] r_order;
    `ALWAYS_FF_RST(clk, w_aresetn,
        if (`RST_ASSERTED(w_aresetn)) r_order <= '0;
        else if (adv)                 r_order <= r_order + 64'(c_retire) + 64'(c1_commit);
    )

    logic [1:0]       rx_valid, rx_commit, rx_mem;
    logic [1:0][31:0] rx_rd_val, rx_rs1, rx_pc_wdata;
    assign rx_valid    = {c1_commit, c_retire};
    assign rx_commit   = {c1_commit, c_commit};
    assign rx_rd_val   = {prf_rdata[8], (h_ser == SER_CSR) ? hc_rdata : h_amo ? am_rd : prf_rdata[6]};
    assign rx_rs1      = {hx_rs1[1], (h_ser == SER_CSR) ? prf_rdata[7] : h_amo ? am_addr : h_rs1};
    assign rx_pc_wdata = {hx_next_pc[1], w_flush ? w_redirect_pc : h_next_pc};
    assign rx_mem      = rx_commit & (hx_is_load | hx_is_store);

    for (genvar k = 0; k < COMMIT_W; k++) begin : g_rvfi
        logic [1:0]  w_off;
        logic [3:0]  w_size_mask;
        logic [31:0] w_data_mask;
        assign w_off = hx_mem_addr[k][1:0];
        always_comb begin
            unique case (hx_insn[k][13:12])
                2'b00:   begin w_size_mask = 4'b0001; w_data_mask = 32'h0000_00FF; end
                2'b01:   begin w_size_mask = 4'b0011; w_data_mask = 32'h0000_FFFF; end
                default: begin w_size_mask = 4'b1111; w_data_mask = 32'hFFFF_FFFF; end
            endcase
        end

        assign rvfi_valid[k]      = w_aresetn && adv && rx_valid[k];
        assign rvfi_order[k]      = r_order + 64'(k);
        assign rvfi_pc_rdata[k]   = hx_pc[k];
        assign rvfi_pc_wdata[k]   = rx_pc_wdata[k];
        assign rvfi_insn[k]       = hx_insn[k];
        assign rvfi_trap[k]       = (k == 0) && c_trap;
        assign rvfi_trap_cause[k] = ((k == 0) && c_trap) ? c_trap_cause : 32'd0;
        assign rvfi_rs1_addr[k]   = hx_insn[k][19:15];
        assign rvfi_rs2_addr[k]   = hx_insn[k][24:20];
        assign rvfi_rs1_rdata[k]  = rx_rs1[k];
        assign rvfi_rs2_rdata[k]  = ((k == 0) && h_amo) ? am_rs2 : hx_rs2[k];
        assign rvfi_rd_addr[k]    = (rx_commit[k] && (hx_rd[k] != 5'd0)) ? hx_rd[k] : 5'd0;
        assign rvfi_rd_wdata[k]   = (rx_commit[k] && (hx_rd[k] != 5'd0)) ? rx_rd_val[k] : 32'd0;
        // An A op (slot 0 only): the word it read and the word it wrote.
        logic w_am;
        assign w_am = (k == 0) && c_amo_go;
        assign rvfi_mem_addr[k]   = w_am ? ((am_read || am_wrote) ? {am_addr[31:2], 2'b00} : 32'd0) :
                                    rx_mem[k] ? {hx_mem_addr[k][31:2], 2'b00} : 32'd0;
        assign rvfi_mem_rmask[k]  = w_am ? {4{am_read}} :
                                    (rx_mem[k] && hx_is_load[k])  ? (w_size_mask << w_off) : 4'd0;
        assign rvfi_mem_wmask[k]  = w_am ? {4{am_wrote}} :
                                    (rx_mem[k] && hx_is_store[k]) ? (w_size_mask << w_off) : 4'd0;
        assign rvfi_mem_rdata[k]  = w_am ? (am_read ? am_rd : 32'd0) :
                                    (rx_mem[k] && hx_is_load[k])  ? hx_mem_rdata[k] : 32'd0;
        assign rvfi_mem_wdata[k]  = w_am ? (am_wrote ? am_wd : 32'd0) :
                                    (rx_mem[k] && hx_is_store[k])
                                    ? ((hx_rs2[k] & w_data_mask) << {w_off, 3'b000}) : 32'd0;
        assign rvfi_bp_pred_taken[k]  = hx_ptaken[k];
        assign rvfi_bp_pred_target[k] = hx_ptaken[k] ? hx_pnpc[k] : 32'd0;
        assign rvfi_bp_mispredict[k]  = ((k == 0) ? c_normal : c1_commit) && hx_mispredict[k];
        assign rvfi_rob_idx[k]        = rob_head_idx + RW'(k);
        assign rvfi_iss_seq[k]        = hx_iss[k];
        assign rvfi_dsp_lat[k]        = r_cycle - hx_stamp[k];
    end

endmodule : gyrfalcon_core

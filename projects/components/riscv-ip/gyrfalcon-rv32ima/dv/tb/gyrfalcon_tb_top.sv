// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: gyrfalcon_tb_top
// Purpose: gyrfalcon_core (the cacheless build, TASK-001) wrapped with
//          a behavioral MEM_WORDS-word unified (von Neumann) word memory:
//          peregrine_tb_top's memory, so peregrine's batteries and their
//          TB drive both cores the same way.  Programs load at time 0 via +imem=<hex>
//          plusargs into $readmemh word arrays; instruction reads are
//          combinational and return the 8-byte-aligned pair (G12), data
//          reads are registered to match the core's block-RAM timing
//          contract.
//
//          Data-memory writes honor dmem_wstrb per byte (the store buffer
//          drains lane-aligned data and strobes).
//
//          A TB backdoor write port (tb_mem_*) lets the rv32ui battery load
//          images through one Verilator build, and the riscv-tests tohost
//          mailbox is observed on the store port.  `mem_wait` is exposed as
//          a top-level input so the mem_wait-pulse test can stall the core.
//
// Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
// Subsystem: riscv-ip/gyrfalcon-rv32ima
//
// Author: sean galloway
// Created: 2026-11-29

`timescale 1ns / 1ps

`include "reset_defs.svh"

module gyrfalcon_tb_top #(
    parameter logic [31:0] RESET_ADDR = 32'h0000_0000,
    // Behavioral memory size in words (power of two).  The default
    // 64 Ki words (256 KiB) serves every directed test and the rv32ui
    // battery; the riscv-arch-test runner sets 512 Ki (2 MiB) because
    // jal-01 is a 1.7 MiB image.  Addresses alias modulo the size.
    parameter int          MEM_WORDS  = 65536,
    // Out-of-order sizes (PRD §4.1), overridable for directed tests.
    parameter int          ROB_ENTRIES = 32,
    parameter int          SB_ENTRIES  = 8,
    // The M unit (stage 2): MUL_DSP 1 = pipelined multiplier, 0 = iterative.
    parameter bit          M_EXT       = 1'b1,
    // gyrfalcon-A (stage 6): 1 builds LR / SC / the AMOs.
    parameter bit          A_EXT       = 1'b0,
    parameter bit          MUL_DSP     = 1'b1,
    // Widths (stage 3, G10): 2 = dual issue / dual commit, 1 = scalar A/B.
    parameter int          DISPATCH_W  = 2,
    parameter int          COMMIT_W    = 2,
    // Stage 4: the predictor and recovery.  RECOVERY_MODE 1 = CKPT_RESTORE
    // (RESTORE_REG 0 = same-cycle restore, the default; 1 = registered),
    // 0 = FLUSH_RESTART.  BP_EN 0 predicts not taken.
    parameter int          RECOVERY_MODE = 1,
    parameter bit          RESTORE_REG   = 1'b0,
    parameter int          NUM_CKPT      = 4,
    parameter bit          BP_EN         = 1'b1
) (
    input  logic        clk,
    input  logic        rst_n,
    input  logic        mem_wait,       // exposed for mem_wait-pulse tests
    // Interrupt pins, driven by the TB (the CLINT arrives with stage 5).
    input  logic        irq_software,
    input  logic        irq_timer,
    input  logic        irq_external,
    output logic        dmem_req,
    output logic [31:0] dmem_addr,
    output logic [3:0]  dmem_wstrb,
    output logic [31:0] dmem_wdata,
    // RVFI, NRET = COMMIT_W slots packed slot 0 in the low bits.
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
    output logic [COMMIT_W-1:0]        rvfi_bp_pred_taken,
    output logic [COMMIT_W-1:0][31:0]  rvfi_bp_pred_target,
    output logic [COMMIT_W-1:0]        rvfi_bp_mispredict,
    output logic [COMMIT_W-1:0][$clog2(ROB_ENTRIES)-1:0] rvfi_rob_idx,
    output logic [COMMIT_W-1:0][15:0]  rvfi_iss_seq,
    output logic [COMMIT_W-1:0][15:0]  rvfi_dsp_lat,
    // TB backdoor image loader: write one word per cycle while held in reset.
    input  logic        tb_mem_we,
    input  logic [31:0] tb_mem_addr,
    input  logic [31:0] tb_mem_wdata
);

    localparam int MEM_ADDR_MSB   = $clog2(MEM_WORDS) + 1;
    localparam int WORD_ADDR_LSB  = 2;
    localparam int BYTE_LANES     = 4;
    localparam int BYTE_WIDTH     = 8;

    logic [31:0] mem [0:MEM_WORDS-1];

    string imem_file;
    string dmem_file;

    logic [31:0] imem_addr;
    logic [63:0] imem_rdata;
    logic [31:0] dmem_rdata_q;
    logic [31:0] dmem_rdata;

    initial begin
        for (int i = 0; i < MEM_WORDS; i++) begin
            mem[i] = '0;
        end
        if ($value$plusargs("imem=%s", imem_file)) begin
            $readmemh(imem_file, mem);
        end
        if ($value$plusargs("dmem=%s", dmem_file)) begin
            $readmemh(dmem_file, mem);
        end
    end

    // The fetch pair (G12): the 8-byte-aligned doubleword holding imem_addr.
    logic [MEM_ADDR_MSB-2:0] w_pair;
    assign w_pair     = imem_addr[MEM_ADDR_MSB:3];
    assign imem_rdata = {mem[{w_pair, 1'b1}], mem[{w_pair, 1'b0}]};

    // Registered-read data memory with store-to-load forwarding.  The core
    // expects block-RAM timing (address in cycle N, data in cycle N+1).  The
    // byte-wise store is applied with blocking assignments before the load
    // word is sampled so a load in MEM sees a store that retires in the same
    // cycle from WB.  dmem_rdata_q is gated on dmem_req: when no request is
    // accepted the read pipeline holds the last requested word, which keeps
    // a load in WB safe during a mem_wait pulse.
    `ALWAYS_FF_RST(clk, rst_n,
        begin
            if (!`RST_ASSERTED(rst_n)) begin
                if (dmem_req && (|dmem_wstrb)) begin
                    for (int b = 0; b < BYTE_LANES; b++) begin
                        if (dmem_wstrb[b]) begin
                            mem[dmem_addr[MEM_ADDR_MSB:WORD_ADDR_LSB]][b*BYTE_WIDTH +: BYTE_WIDTH]
                                = dmem_wdata[b*BYTE_WIDTH +: BYTE_WIDTH];
                        end
                    end
                end
            end
            if (tb_mem_we) begin
                mem[tb_mem_addr[MEM_ADDR_MSB:WORD_ADDR_LSB]] = tb_mem_wdata;
            end
            if (dmem_req) begin
                dmem_rdata_q <= mem[dmem_addr[MEM_ADDR_MSB:WORD_ADDR_LSB]];
            end
        end
    )
    assign dmem_rdata = dmem_rdata_q;

    gyrfalcon_core #(
        .RESET_ADDR  (RESET_ADDR),
        .NUM_PREGS   (32 + ROB_ENTRIES),
        .ROB_ENTRIES (ROB_ENTRIES),
        .SB_ENTRIES  (SB_ENTRIES),
        .M_EXT       (M_EXT),
        .A_EXT       (A_EXT),
        .MUL_DSP     (MUL_DSP),
        .DISPATCH_W  (DISPATCH_W),
        .COMMIT_W    (COMMIT_W),
        .RECOVERY_MODE (RECOVERY_MODE),
        .RESTORE_REG (RESTORE_REG),
        .NUM_CKPT    (NUM_CKPT),
        .BP_EN       (BP_EN)
    ) u_gyrfalcon_core (
        .clk            (clk),
        .rst_n          (rst_n),
        .mem_wait       (mem_wait),
        .imem_addr      (imem_addr),
        .imem_addr_next (),
        .imem_rdata     (imem_rdata),
        .imem_stall     (1'b0),
        .imem_fault     (1'b0),
        .dmem_req       (dmem_req),
        .dmem_ready     (1'b1),
        .dmem_addr      (dmem_addr),
        .dmem_rdata     (dmem_rdata),
        .dmem_rvalid    (1'b0),
        .dmem_rerr      (1'b0),
        .dmem_wstrb     (dmem_wstrb),
        .dmem_wdata     (dmem_wdata),
        .fencei_req     (),
        .fencei_done    (1'b0),
        .irq_software   (irq_software),
        .irq_timer      (irq_timer),
        .irq_external   (irq_external),
        .irq_buserr     (1'b0),
        .buserr_info    (32'd0),
        .buserr_clear   (),
        .rvfi_valid     (rvfi_valid),
        .rvfi_order     (rvfi_order),
        .rvfi_pc_rdata  (rvfi_pc_rdata),
        .rvfi_pc_wdata  (rvfi_pc_wdata),
        .rvfi_insn      (rvfi_insn),
        .rvfi_trap      (rvfi_trap),
        .rvfi_rs1_addr  (rvfi_rs1_addr),
        .rvfi_rs2_addr  (rvfi_rs2_addr),
        .rvfi_rs1_rdata (rvfi_rs1_rdata),
        .rvfi_rs2_rdata (rvfi_rs2_rdata),
        .rvfi_rd_addr   (rvfi_rd_addr),
        .rvfi_rd_wdata  (rvfi_rd_wdata),
        .rvfi_mem_addr  (rvfi_mem_addr),
        .rvfi_mem_rmask (rvfi_mem_rmask),
        .rvfi_mem_wmask (rvfi_mem_wmask),
        .rvfi_mem_rdata (rvfi_mem_rdata),
        .rvfi_mem_wdata (rvfi_mem_wdata),
        .rvfi_trap_cause(rvfi_trap_cause),
        .rvfi_bp_pred_taken (rvfi_bp_pred_taken),
        .rvfi_bp_pred_target(rvfi_bp_pred_target),
        .rvfi_bp_mispredict (rvfi_bp_mispredict),
        .rvfi_rob_idx       (rvfi_rob_idx),
        .rvfi_iss_seq       (rvfi_iss_seq),
        .rvfi_dsp_lat       (rvfi_dsp_lat)
    );

endmodule : gyrfalcon_tb_top

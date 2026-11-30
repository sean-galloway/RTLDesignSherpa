// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: gyrfalcon_prf
// Purpose: The merged physical register file (PRD §4.3, G9): every value
//          lives here and only here, written from the two CDBs.  p0 is
//          hard-wired zero (x0's permanent mapping).
//
// Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
// Subsystem: riscv-ip/gyrfalcon-rv32ima
//
// Author: sean galloway
// Created: 2026-11-29
//
// Parameters:
//   - NUM_PREGS: registers (PRD default 64).
//   - NR: combinational read ports.
//
// Notes:
//   - Two write ports (CDB0, CDB1), never to the same register in a cycle
//     (each register has one producer in flight).  No reset: a register is
//     read only after its producer wrote it (the busy bits), except p0,
//     which is never written and reads zero.

`timescale 1ns / 1ps

module gyrfalcon_prf #(
    parameter int NUM_PREGS = 64,
    parameter int NR        = 8,
    localparam int PW = $clog2(NUM_PREGS)
) (
    input  logic                  clk,
    input  logic                  adv,
    input  logic [1:0]            wen,
    input  logic [1:0][PW-1:0]    waddr,
    input  logic [1:0][31:0]      wdata,
    input  logic [NR-1:0][PW-1:0] raddr,
    output logic [NR-1:0][31:0]   rdata
);

    logic [31:0] r_regs [NUM_PREGS];

    always_ff @(posedge clk) begin
        if (adv) begin
            for (int w = 0; w < 2; w++) begin
                if (wen[w] && (waddr[w] != '0)) r_regs[waddr[w]] <= wdata[w];
            end
        end
    end

    always_comb begin
        for (int r = 0; r < NR; r++) begin
            rdata[r] = (raddr[r] == '0) ? 32'd0 : r_regs[raddr[r]];
        end
    end

endmodule : gyrfalcon_prf

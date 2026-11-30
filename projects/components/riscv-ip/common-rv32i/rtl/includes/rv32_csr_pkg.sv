// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: rv32_csr_pkg
// Purpose: The machine-mode vocabulary rv32_csr and the cores around it
//          share: mcause exception and interrupt codes, and the addresses of
//          the CSRs rv32_csr implements.  Split out of peregrine_pkg when the
//          CSR file moved to common-rv32i (common-rv32i TASK-004), so a core
//          with different pipeline structs (gyrfalcon) uses the same codes.
//
// Documentation: projects/components/riscv-ip/common-rv32i/README.md
// Subsystem: riscv-ip/common-rv32i
//
// Author: sean galloway
// Created: 2026-11-29

`timescale 1ns / 1ps

package rv32_csr_pkg;

  // mcause exception codes (privileged spec, table 3.6).
  localparam logic [30:0] MCAUSE_IALIGN  = 31'd0;
  localparam logic [30:0] MCAUSE_IFAULT  = 31'd1;   // instruction access fault
  localparam logic [30:0] MCAUSE_ILL     = 31'd2;
  localparam logic [30:0] MCAUSE_EBREAK  = 31'd3;
  localparam logic [30:0] MCAUSE_LALIGN  = 31'd4;
  localparam logic [30:0] MCAUSE_LFAULT  = 31'd5;   // load access fault
  localparam logic [30:0] MCAUSE_SALIGN  = 31'd6;
  localparam logic [30:0] MCAUSE_SFAULT  = 31'd7;   // store/AMO access fault
  localparam logic [30:0] MCAUSE_ECALL_M = 31'd11;
  // Interrupt codes (mcause[31] = 1).
  localparam logic [30:0] MCAUSE_MSI     = 31'd3;
  localparam logic [30:0] MCAUSE_MTI     = 31'd7;
  localparam logic [30:0] MCAUSE_MEI     = 31'd11;
  // Platform local interrupt 16 (peregrine TASK-005): amber's failed dirty
  // write-back, an imprecise bus-error report (codes >= 16 are the
  // platform's, privileged spec 3.1.9).
  localparam logic [30:0] MCAUSE_BUSERR  = 31'd16;

  // CSR addresses rv32_csr implements (peregrine PRD P6).
  localparam logic [11:0] CSR_MSTATUS    = 12'h300;
  localparam logic [11:0] CSR_MISA       = 12'h301;
  localparam logic [11:0] CSR_MIE        = 12'h304;
  localparam logic [11:0] CSR_MTVEC      = 12'h305;
  localparam logic [11:0] CSR_MSTATUSH   = 12'h310;
  localparam logic [11:0] CSR_MSCRATCH   = 12'h340;
  localparam logic [11:0] CSR_MEPC       = 12'h341;
  localparam logic [11:0] CSR_MCAUSE     = 12'h342;
  localparam logic [11:0] CSR_MTVAL      = 12'h343;
  localparam logic [11:0] CSR_MIP        = 12'h344;
  // Custom machine read/write CSR (peregrine TASK-005; 0x7C0-0x7FF is the
  // custom M-mode range).  Read: the failed write-back's line address in
  // [31:2], bit 1 = overflow (another failed while it was held), bit 0 =
  // valid (= mip.16).  Any write clears the status (the value is ignored).
  localparam logic [11:0] CSR_MBUSERR    = 12'h7C0;
  localparam logic [11:0] CSR_MVENDORID  = 12'hF11;
  localparam logic [11:0] CSR_MARCHID    = 12'hF12;
  localparam logic [11:0] CSR_MIMPID     = 12'hF13;
  localparam logic [11:0] CSR_MHARTID    = 12'hF14;
  localparam logic [11:0] CSR_MCONFIGPTR = 12'hF15;

endpackage : rv32_csr_pkg

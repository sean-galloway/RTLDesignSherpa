// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: gyrfalcon_pkg
// Purpose: gyrfalcon's own vocabulary: the exception codes an instruction
//          carries from where it is detected to the ROB head, and the
//          recovery-mode encoding (PRD G8).  The ISA vocabulary is
//          rv32i_pkg's, the CSR addresses and mcause codes rv32_csr_pkg's.
//
// Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
// Subsystem: riscv-ip/gyrfalcon-rv32ima
//
// Author: sean galloway
// Created: 2026-11-29

`timescale 1ns / 1ps

package gyrfalcon_pkg;

  import rv32i_pkg::*;

  // Exception carried in a ROB entry; EXC_NONE is "commits normally".
  // Decode raises ECALL / EBREAK / ILL (rv32i_decode's halt causes), the
  // execute units IALIGN / LALIGN / SALIGN, the CSR unit at the head ILL.
  localparam logic [3:0] EXC_NONE   = HALT_NONE;
  localparam logic [3:0] EXC_ECALL  = HALT_ECALL;
  localparam logic [3:0] EXC_EBREAK = HALT_EBREAK;
  localparam logic [3:0] EXC_IALIGN = HALT_IALIGN;
  localparam logic [3:0] EXC_LALIGN = HALT_LALIGN;
  localparam logic [3:0] EXC_SALIGN = HALT_SALIGN;
  localparam logic [3:0] EXC_ILL    = HALT_ILL;
  // Access faults (stage 5, the cached build): codes outside rv32i_pkg's
  // HALT_* set, as peregrine_pkg's EXC_IFAULT.
  localparam logic [3:0] EXC_IFAULT = 4'h6;   // instruction access fault
  localparam logic [3:0] EXC_LFAULT = 4'h7;   // load access fault
  // gyrfalcon-A (stage 6): an SC or AMO is a store for trap purposes, so an
  // AMO whose read fails is a store/AMO access fault (cause 7, as spike).
  localparam logic [3:0] EXC_SFAULT = 4'h8;   // store/AMO access fault

  // RECOVERY_MODE (PRD §4.6, G8).
  localparam int FLUSH_RESTART = 0;
  localparam int CKPT_RESTORE  = 1;

  // Serializing instruction kinds, executed at the ROB head (PRD G17).
  typedef enum logic [1:0] {
    SER_NONE   = 2'd0,
    SER_CSR    = 2'd1,
    SER_MRET   = 2'd2,
    SER_FENCEI = 2'd3
  } ser_e;

endpackage : gyrfalcon_pkg

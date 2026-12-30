// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_xddr4_dfi_cmd_formatter
// Moved:  from andesite_dfi_cmd_formatter (research-ip/andesite-ddr4-lpddr4) to
//         common-ip, memory-controllers MC-066 step 1 (2026-12-29): renamed,
//         family types from mc_common_pkg, reset macros. Behaviour unchanged.
// Purpose: Internal-opcode to DFI 4.0 DDR4 command-pin encoding
//
// Documentation:
//   projects/components/mem-ctrl-ip/docs/shared_mas/ch_dfi_4p0_plane/01_dfi_4p0_plane.md
//   (shared by andesite and diorite; history: the older andesite_mas ch02_blocks
//   pages and Table numbers cited below describe the pre-move andesite copy)
//
// The JESD79-4 command truth table is the contract (digest:
// research-ip/andesite-ddr4-lpddr4/docs/simplified_ddr4/ch03_commands/
// 01_truth_tables.md). CKE high; CS_n low on every row but DES:
//
//   op            ACT_n RAS_n CAS_n WE_n   A10
//   DES (idle)      1     1     1     1     -     (CS_n HIGH)
//   ACT             0    A16   A15   A14   row    (ACT_n low IS the activate)
//   RD  / RDA       1     1     0     1    0 / 1
//   WR  / WRA       1     1     0     0    0 / 1
//   MRS             1     0     0     0    MR data
//   REF             1     0     0     1     -
//   PRE / PREA      1     0     1     0    0 / 1
//   ZQCS / ZQCL     1     1     1     0    0 / 1
//
// ACT_n is low for ACT and for nothing else: with ACT_n low a DDR4 device
// reads RAS_n/CAS_n/WE_n as A16/A15/A14, so any other command driven with
// ACT_n low is an ACTIVATE on the wire. memory-controllers BUG-024
// (2026-12-29): MRS and REF were driven with ACT_n low, as the
// andesite-local MAS Table 2.3 and docs/kmaps/generated/01_ddr4_command_table.md
// under research-ip/andesite-ddr4-lpddr4/ still show; those two rows are wrong,
// not this file. The shared chapter's Table DC.4 is the correct table.
//
// ACT carries the row twice (memory-controllers BUG-025, 2026-12-29): row bits
// A16/A15/A14 on RAS_n/CAS_n/WE_n, which is where a device and a pass-through
// PHY read them (JESD79-4 ACT row; DFI 4.0 digest ch04 01_command_mapping.md),
// and the whole row on dfi_address as before. Until BUG-025 the three pins sat
// at 1 on ACT, so a 15-bit-row part opened the A14 = 1 row for every A14 = 0
// row. Row bits the part does not have arrive here as 0 (the caller
// zero-extends) and are driven 0, which is what JESD79-4 asks of an unused
// address bit. CA parity counts every PIN once -- ACT_n, RAS_n/A16, CAS_n/A15,
// WE_n/A14, BG, BA, A17, A13..A0 -- so dfi_address[16:14], which are not pins,
// are left out of the XOR.
//
// Idle is DESELECT (CS_n high), also BUG-025: OP_NOP and every op with no DDR4
// encoding leave CS_n high. JESD79-4 wants DES in every gap of the init
// sequence and as the only filler once CA parity is on; NOP (CS_n low, 1111)
// is for gear-down sync and MPSM exit, which this controller does not do.
// AP (A10) is an address input, not a pin: RDA/WRA/PREA/ZQCL share the
// RD/WR/PRE/ZQ pin encodings with col_i[10] set. Signal names follow the
// DFI 4.0 catalog (*_cs, no *_cs_n; TASK-005 study). LPDDR4 drives the DDR4
// pins to the deselected idle posture; the CA-bus submodule is the
// TASK-008 follow-on, not a half-built branch.
//
// Author: sean galloway
// Created: 2026-10-04

`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_xddr4_dfi_cmd_formatter #(
    parameter int ADDR_WIDTH = 18,
    parameter int BANK_WIDTH = 2,
    parameter int BG_WIDTH   = 2,
    parameter int RANKS      = 1,
    // RANKS==1 still needs a one-bit index port.
    parameter int RANK_W     = (RANKS > 1) ? $clog2(RANKS) : 1
) (
    input  logic                      clk,
    input  logic                      rst_n,

    input  mc_common_pkg::dram_op_e    op_i,
    input  logic [BANK_WIDTH-1:0]     bank_i,
    input  logic [BG_WIDTH-1:0]       bg_i,
    input  logic [ADDR_WIDTH-1:0]     row_i,
    input  logic [ADDR_WIDTH-1:0]     col_i,
    input  logic [RANK_W-1:0]         rank_i,
    input  mc_common_pkg::memtype_e    memtype_i,
    input  logic                      parity_en_i,

    output logic [RANKS-1:0]          dfi_cs,        // active low; v4.0 name
    output logic                      dfi_act_n,
    output logic                      dfi_ras_n,
    output logic                      dfi_cas_n,
    output logic                      dfi_we_n,
    output logic [BANK_WIDTH-1:0]     dfi_bank,
    output logic [BG_WIDTH-1:0]       dfi_bg,
    output logic [ADDR_WIDTH-1:0]     dfi_address,
    output logic                      dfi_cke,
    output logic                      dfi_parity_in
);

    import mc_common_pkg::*;   // Vivado: pkg export of the family symbols is not honored; import explicitly

    // dfi_address bits that are not device pins: A16..A14 share RAS_n /
    // CAS_n / WE_n (truncates cleanly when ADDR_WIDTH < 17).
    localparam logic [ADDR_WIDTH-1:0] SHARED_PIN_MASK = ADDR_WIDTH'(18'h1C000);

    // Combinational encode per the JESD79-4 truth table in the header.
    // Default is the DES posture (CS_n and all command pins high). Only
    // OP_ACT drives ACT_n low.
    logic                    w_act_n, w_ras_n, w_cas_n, w_we_n;
    logic [RANKS-1:0]        w_cs;
    logic                    w_ddr4_en;
    logic                    w_sel;      // this op has a DDR4 encoding: select the rank
    logic [17:0]             w_row18;    // row, zero-extended to A17..A0
    logic [ADDR_WIDTH-1:0]   w_address;  // what dfi_address carries this cycle

    assign w_row18   = 18'(row_i);
    // ACT carries the row; every other command carries col_i (column address
    // for RD/WR, MR data for MRS, A10 variants for PREA/RDA/WRA/ZQCL).
    assign w_address = (op_i == OP_ACT) ? row_i : col_i;

    always_comb begin
        w_ddr4_en = (memtype_i == MEMTYPE_DDR4);

        w_act_n = 1'b1;
        w_ras_n = 1'b1;
        w_cas_n = 1'b1;
        w_we_n  = 1'b1;
        w_sel   = 1'b0;

        if (w_ddr4_en) begin
            unique case (op_i)
                OP_ACT: begin
                    // JESD79-4: with ACT_n low the three command pins are
                    // row address bits A16 / A15 / A14.
                    w_sel   = 1'b1;
                    w_act_n = 1'b0;
                    w_ras_n = w_row18[16];
                    w_cas_n = w_row18[15];
                    w_we_n  = w_row18[14];
                end
                OP_RD, OP_RDA: begin
                    w_sel   = 1'b1;
                    w_cas_n = 1'b0;
                end
                OP_WR, OP_WRA: begin
                    w_sel   = 1'b1;
                    w_cas_n = 1'b0;
                    w_we_n  = 1'b0;
                end
                OP_MRS: begin
                    w_sel   = 1'b1;
                    w_ras_n = 1'b0;
                    w_cas_n = 1'b0;
                    w_we_n  = 1'b0;
                end
                OP_REF: begin
                    w_sel   = 1'b1;
                    w_ras_n = 1'b0;
                    w_cas_n = 1'b0;
                end
                OP_PRE, OP_PREA: begin
                    w_sel   = 1'b1;
                    w_ras_n = 1'b0;
                    w_we_n  = 1'b0;
                end
                OP_ZQCS, OP_ZQCL: begin
                    w_sel   = 1'b1;
                    w_we_n  = 1'b0;
                end
                // OP_NOP, and REFPB/SREFE/SREFX/DPDE/OP_MPC, which have no
                // DDR4 pin encoding (REFPB and MPC are LPDDR4-breadth;
                // SREF/DPD ride the dormant pair): DESELECT, CS_n high.
                default: ;
            endcase
        end

        // Chip select: one-hot-low decode of the rank index, on a cycle that
        // carries a command. Idle is DESELECT; non-DDR4 deselects the DDR4
        // bus entirely (LPDDR4 breadth: CA-bus path).
        w_cs = {RANKS{1'b1}};
        if (w_sel)
            w_cs[rank_i] = 1'b0;
    end

    // Registered pipeline (MAS Timing section: one stage).
    `ALWAYS_FF_RST(clk, rst_n, begin
        if (`RST_ASSERTED(rst_n)) begin
            dfi_cs        <= {RANKS{1'b1}};
            dfi_act_n     <= 1'b1;
            dfi_ras_n     <= 1'b1;
            dfi_cas_n     <= 1'b1;
            dfi_we_n      <= 1'b1;
            dfi_bank      <= '0;
            dfi_bg        <= '0;
            dfi_address   <= '0;
            dfi_cke       <= 1'b0;
            dfi_parity_in <= 1'b0;
        end else begin
            dfi_cs        <= w_cs;
            dfi_act_n     <= w_act_n;
            dfi_ras_n     <= w_ras_n;
            dfi_cas_n     <= w_cas_n;
            dfi_we_n      <= w_we_n;
            dfi_bank      <= bank_i;
            dfi_bg        <= bg_i;
            dfi_address   <= w_address;
            dfi_cke       <= (memtype_i == MEMTYPE_DDR4);
            // CA parity (even) over every pin once: the four command pins
            // (A16..A14 ride three of them on ACT), BA, BG, and the address
            // pins A17, A13..A0. Qualified by parity_en_i (set by the init
            // sequence per MAS ch02 02_init_sequencer).
            dfi_parity_in <= parity_en_i &
                             (^{w_act_n, w_ras_n, w_cas_n, w_we_n,
                                bank_i, bg_i,
                                (w_address & ~SHARED_PIN_MASK)});
        end
    end)

endmodule : mc_xddr4_dfi_cmd_formatter

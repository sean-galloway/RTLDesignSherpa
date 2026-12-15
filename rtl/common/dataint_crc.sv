// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2025 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: dataint_crc
// Purpose: //   Parameterized CRC (Cyclic Redundancy Check) calculator supporting ~300 standard
//
// Documentation: docs/markdown/rtl-common/index.md
// Subsystem: common
//
// Author: sean galloway
// Created: 2025-10-18

`timescale 1ns / 1ps

//==============================================================================
// Module: dataint_crc
//==============================================================================
// Description:
//   Parameterized CRC (Cyclic Redundancy Check) calculator supporting ~300 standard
//   CRC algorithms via runtime configuration. Uses cascaded XOR-shift architecture
//   for parallel byte-wise processing. Supports configurable polynomial, initialization
//   value, input/output bit reflection, and final XOR. Critical for data integrity
//   in communication protocols, storage systems, and error detection.
//
// Features:
//   - Supports CRC-8, CRC-16, CRC-32, CRC-64 (any width 8-64 bits)
//   - Runtime programmable polynomial, init, and XOR-out values
//   - Input bit reflection (REFIN) for LSB-first protocols
//   - Output bit reflection (REFOUT) for result formatting
//   - Cascaded architecture for multi-byte parallel processing
//   - Chunk-based computation (processes DATA_WIDTH/8 bytes per cycle)
//   - Variable-length data support via cascade_sel
//   - Registered output for pipelining
//
//------------------------------------------------------------------------------
// Parameters:
//------------------------------------------------------------------------------
//   DATA_WIDTH:
//     Description: Input data bus width (bits)
//     Type: int
//     Range: 8 to 512 (must be multiple of 8)
//     Default: 64
//     Constraints: DATA_WIDTH = CHUNKS × 8
//
//   CRC_WIDTH:
//     Description: CRC polynomial width (bits)
//     Type: int
//     Range: 8, 16, 32, 64
//     Default: 64
//     Constraints: Common: 8 (CRC-8), 16 (CRC-16), 32 (CRC-32), 64 (CRC-64)
//
//   REFIN:
//     Description: Reflect input data bits (LSB-first protocols)
//     Type: int
//     Range: 0 or 1
//     Default: 1
//     Constraints: 1 = Reverse bit order within each byte, 0 = Direct
//
//   REFOUT:
//     Description: Reflect output CRC bits (result formatting)
//     Type: int
//     Range: 0 or 1
//     Default: 1
//     Constraints: 1 = Reverse CRC bit order, 0 = Direct
//
//   Derived Parameters (localparam - computed automatically):
//     CHUNKS (CH): Number of 8-bit bytes processed per cycle (DATA_WIDTH / 8)
//     CW: Convenience alias for CRC_WIDTH (used in internal signal declarations)
//     DW: Convenience alias for DATA_WIDTH (used in internal signal declarations)
//     CH: Convenience alias for CHUNKS (used in array indexing)
//
//------------------------------------------------------------------------------
// Ports:
//------------------------------------------------------------------------------
//   Inputs:
//     POLY[CRC_WIDTH-1:0]:      CRC polynomial (runtime programmable)
//     POLY_INIT[CRC_WIDTH-1:0]: Initial CRC value (seed)
//     XOROUT[CRC_WIDTH-1:0]:    Final XOR mask for output
//     clk:                      Clock input
//     rst_n:                    Asynchronous active-low reset
//     load_crc_start:           Reset CRC to POLY_INIT (start new calc)
//     load_from_cascade:        Load intermediate result from cascade
//     cascade_sel[CHUNKS-1:0]:  One-hot: Select cascade stage (for variable length)
//     data[DATA_WIDTH-1:0]:     Input data to process
//
//   Outputs:
//     crc[CRC_WIDTH-1:0]:       Computed CRC value (registered)
//
//------------------------------------------------------------------------------
// Timing:
//------------------------------------------------------------------------------
//   Latency:        2 cycles (cascade computation + output register)
//   Throughput:     CHUNKS bytes per cycle
//   Clock-to-Q:     Registered output (1 FF delay)
//   Reset:          Asynchronous. The accumulator reads POLY_INIT from reset
//                   (applied synchronously through r_seed_pending, so the
//                   register itself resets to a constant -- rtl/common
//                   BUG-014); the `crc` OUTPUT register resets to 0, not to
//                   POLY_INIT. On load_crc_start the output takes the raw seed
//                   POLY_INIT, while every other cycle it takes the
//                   conditioned value reflect(r_crc_value) ^ XOROUT -- so for
//                   REFOUT=1 or XOROUT != 0 that one cycle is in a different
//                   format from steady state.
//
//------------------------------------------------------------------------------
// Behavior:
//------------------------------------------------------------------------------
//   CRC Computation Flow:
//   1. Input Reflection (if REFIN=1): Reverse bits within each byte
//   2. Cascade Processing: Each chunk XORs with previous CRC, shifts by 8 bits
//   3. Output Reflection (if REFOUT=1): Reverse all CRC bits
//   4. Final XOR: Result XORed with XOROUT mask
//   5. Register Output: Store result in crc register
//
//   Cascade Architecture:
//   - Stage 0: r_crc_value XOR data[7:0] → w_cascade[0]
//   - Stage 1: w_cascade[0] XOR data[15:8] → w_cascade[1]
//   - Stage N: w_cascade[N-1] XOR data[N*8+7:N*8] → w_cascade[N]
//   - Final: w_cascade[CHUNKS-1] → (reflect) → (XOR) → crc
//
//   Variable-Length Data:
//   - cascade_sel selects which cascade stage contains final result
//   - Example: 3-byte data → cascade_sel = 4'b0100 (select stage 2)
//   - Allows processing 1 to CHUNKS bytes per transaction
//
//   Common CRC Standards (examples):
//   | Algorithm    | Width | POLY       | INIT       | REFIN | REFOUT | XOROUT     |
//   |--------------|-------|------------|------------|-------|--------|------------|
//   | CRC-32       | 32    | 0x04C11DB7 | 0xFFFFFFFF | 1     | 1      | 0xFFFFFFFF |
//   | CRC-16-CCITT | 16    | 0x1021     | 0xFFFF     | 0     | 0      | 0x0000     |
//   | CRC-8        | 8     | 0x07       | 0x00       | 0     | 0      | 0x00       |
//   | CRC-64-ECMA  | 64    | 0x42F0E...| 0x00...    | 0     | 0      | 0x00...    |
//
//   Timing Diagram (CRC-8, DATA_WIDTH=16, 2 chunks):
//
//   {signal: [
//     {name: 'clk',              wave: 'p.........'},
//     {name: 'rst_n',            wave: '01........'},
//     {},
//     {name: 'load_crc_start',   wave: '0.10......'},
//     {name: 'data[15:0]',       wave: 'x..3.4....', data: ['AB','CD']},
//     {name: 'POLY[7:0]',        wave: '2.........', data: ['07']},
//     {},
//     {name: 'r_crc_value[7:0]', wave: 'x.2.3.4...', data: ['00','X1','X2']},
//     {name: 'w_cascade[0][7:0]', wave: 'x..3.4....', data: ['C0','C0']},
//     {name: 'w_cascade[1][7:0]', wave: 'x..3.4....', data: ['C1','C1']},
//     {},
//     {name: 'crc[7:0]',         wave: 'x..2..3.4.', data: ['00','R1','R2']},
//     {},
//     {name: 'Event',            wave: 'x..2.3.4..', data: ['Init','Proc AB','Proc CD']}
//   ]}
//
//------------------------------------------------------------------------------
// Usage Example:
//------------------------------------------------------------------------------
//   // CRC-32 (Ethernet) - Most common configuration
//   dataint_crc #(
//       .DATA_WIDTH(64),      // Process 8 bytes/cycle
//       .CRC_WIDTH(32),
//       .REFIN(1),            // LSB-first input
//       .REFOUT(1)            // LSB-first output
//   ) u_crc32 (
//       .POLY      (32'h04C11DB7),
//       .POLY_INIT (32'hFFFFFFFF),
//       .XOROUT    (32'hFFFFFFFF),
//       .clk       (clk),
//       .rst_n     (rst_n),
//       .load_crc_start  (pkt_start),      // pulse once to seed with POLY_INIT
//       .load_from_cascade(pkt_valid),     // MUST be high on every data beat --
//                                          // this is the ONLY path that advances
//                                          // the accumulator. Tying it low leaves
//                                          // crc stuck at reflect(POLY_INIT)^XOROUT.
//       .cascade_sel     (byte_count_onehot),  // one-hot: which chunk is last
//       .data      (pkt_data),
//       .crc       (pkt_crc)
//   );
//
//   // CRC-16-CCITT (X.25, HDLC)
//   dataint_crc #(
//       .DATA_WIDTH(32),
//       .CRC_WIDTH(16),
//       .REFIN(0),
//       .REFOUT(0)
//   ) u_crc16 (
//       .POLY      (16'h1021),
//       .POLY_INIT (16'hFFFF),
//       .XOROUT    (16'h0000),
//       .clk       (clk),
//       .rst_n     (rst_n),
//       .load_crc_start(frame_start),
//       .load_from_cascade(frame_valid),   // see note above -- required per beat
//       .cascade_sel(4'b1000),  // ONE-HOT: selects the 4th (last) chunk.
//                               // 4'b1111 happens to work only because the
//                               // selection loop takes the highest set bit.
//       .data      (frame_data),
//       .crc       (frame_crc)
//   );
//
//------------------------------------------------------------------------------
// Notes:
//------------------------------------------------------------------------------
//   - **DATA_WIDTH must be multiple of 8** (byte-aligned processing)
//   - 250 CRC standards are exercised by the test suite; the parameter table is
//     crc_parameters in bin/TBClasses/common/crc_testing.py
//   - REFIN/REFOUT implement bit-reversal for protocol compatibility
//   - Cascade architecture allows high throughput (multiple bytes/cycle)
//   - load_crc_start: Pulse at start of packet/frame
//   - cascade_sel: Use for variable-length data (one-hot encode last valid chunk)
//   - **Polynomial representation:** Use non-reflected form (e.g., 0x04C11DB7 for CRC-32)
//   - XOROUT: Typically 0x00 or 0xFF...FF depending on standard
//   - **Critical path:** Cascade chain (limits max DATA_WIDTH for timing)
//   - For high speed: Reduce DATA_WIDTH or pipeline cascade stages
//   - Uses dataint_crc_xor_shift_cascade internally (8-bit XOR-shift per stage)
//   - **Synthesis:** Cascade generates CH instances of xor_shift_cascade
//   - Output registered: Adds 1 cycle latency but improves timing
//   - **Common mistake:** Using reflected polynomial (use standard non-reflected form)
//
//------------------------------------------------------------------------------
// Related Modules:
//------------------------------------------------------------------------------
//   - dataint_crc_xor_shift_cascade.sv - Single 8-bit cascade stage (used internally)
//   - dataint_crc_xor_shift.sv - Bit-level XOR-shift (used by cascade)
//   - dataint_parity.sv - Simple parity error detection
//   - dataint_ecc_hamming_encode_secded.sv - ECC encoding (stronger than CRC)
//
//------------------------------------------------------------------------------
// Test:
//------------------------------------------------------------------------------
//   Location: val/common/test_dataint_crc.py
//   Run: pytest val/common/test_dataint_crc.py -v
//   Coverage: 89%
//   Key Test Scenarios:
//     - CRC-32 (Ethernet) verification against known vectors
//     - CRC-16-CCITT verification
//     - CRC-8 verification
//     - REFIN=0/1 modes
//     - REFOUT=0/1 modes
//     - Variable-length data (cascade_sel)
//     - Multi-cycle packet processing
//
//==============================================================================

`include "reset_defs.svh"
module dataint_crc #(
    parameter int DATA_WIDTH = 64,     // Adjustable data width
    parameter int CRC_WIDTH = 64,      // CRC polynomial width
    parameter int REFIN = 1,
    parameter int REFOUT = 1,
    // CHUNKS is used by the `cascade_sel` port below, so it must be elaborated
    // BEFORE the port list -- a body localparam is elaborated after it.
    // Back references are accepted by some front ends and rejected by others
    // (iverilog rejects). Derived, not configurable: leave the default alone.
    //
    // NB: do not begin a comment with the tool name "verilator" -- it is parsed
    // as a lint pragma and the file then fails to compile.
    parameter int CHUNKS = DATA_WIDTH / 8
) (
    input  logic [CRC_WIDTH-1:0]  POLY,
    input  logic [CRC_WIDTH-1:0]  POLY_INIT,
    input  logic [CRC_WIDTH-1:0]  XOROUT,
    input  logic                  clk,
    input  logic                  rst_n,
    input  logic                  load_crc_start,
    input  logic                  load_from_cascade,
    input  logic [    CHUNKS-1:0] cascade_sel,        // one hot encoded
    input  logic [DATA_WIDTH-1:0] data,
    output logic [ CRC_WIDTH-1:0] crc
);

    // =======================================================================
    // Derived Parameters (computed from parameters)
    // =======================================================================
    // CHUNKS is now a parameter in the port list above (it is used by
    // cascade_sel); redeclaring it here would shadow it.
    localparam int CW = CRC_WIDTH;           // Convenience alias for CRC width
    localparam int DW = DATA_WIDTH;          // Convenience alias for data width
    localparam int CH = CHUNKS;              // Convenience alias for chunks

    logic [CW-1:0] r_crc_value;
    logic          r_seed_pending;   // set by reset: w_crc_acc reads POLY_INIT
    logic [CW-1:0] w_crc_acc;        // effective accumulator (see below)
    logic [CW-1:0] w_poly;
    logic [7:0]    w_block_data[CH];  // verilog_lint: waive unpacked-dimensions-range-ordering
    // verilator lint_off UNOPTFLAT
    // w_cascade is a FEED-FORWARD chain of per-chunk cascade stages (stage i is
    // driven from stage i-1 in the generate below) -- not a real combinational
    // loop. Verilator's UNOPTFLAT is a false positive from whole-array-signal
    // granularity; waive at the source so all consumers build clean.
    logic [CW-1:0] w_cascade[CH];  // verilog_lint: waive unpacked-dimensions-range-ordering
    // verilator lint_on UNOPTFLAT
    logic [CW-1:0] w_result, w_result_xor, w_selected_cascade_output;

    assign w_poly = POLY;

    ////////////////////////////////////////////////////////////////////////////
    // Reflect input data if REFIN is enabled
    genvar i, j, idx;
    generate
        // FIX: Use explicit comparison for REFIN
        if (REFIN != 0) begin : gen_reflect_inputs
            for (genvar i = 0; i < CH; i++) begin : gen_ch_reflect
                for (genvar j = 0; j < 8; j++) begin : gen_bit_reflect
                    assign w_block_data[i][j] = data[i*8+7-j];
                end
            end
        end else begin : gen_direct_assign_inputs
            for (genvar i = 0; i < CH; i++) begin : gen_ch_direct
                assign w_block_data[i] = data[i*8+:8];
            end
        end
    endgenerate

    ////////////////////////////////////////////////////////////////////////////
    // Select the correct drop off point for the cascade depending on the length of data
    always_comb begin
        w_selected_cascade_output = POLY_INIT;  // Default to initial value
        for (int i = 0; i < CH; i++) begin
            if (cascade_sel[i]) begin
                w_selected_cascade_output = w_cascade[i];
            end
        end
    end

    // Accumulator. The seed POLY_INIT is a PORT, so the register cannot take
    // it as an async reset value: that needs an asynchronous load, which
    // Vivado builds as equal-priority set/clear and flags (Synth 8-7137,
    // rtl/common BUG-014). The register resets to a constant and the seed is
    // applied synchronously instead:
    //   - r_seed_pending is set by reset and clears on the first clock after
    //     it; while set, the effective accumulator w_crc_acc is POLY_INIT
    //     itself (live, exactly what the old async load presented).
    //   - On that first clock the register loads whatever the old one would
    //     have: POLY_INIT, or the cascade computed from POLY_INIT.
    // So w_crc_acc is cycle-identical to the old r_crc_value from reset
    // onward, for any POLY_INIT, whether or not the user pulses
    // load_crc_start first.
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_crc_value    <= '0;
            r_seed_pending <= 1'b1;
        end else begin
            r_seed_pending <= 1'b0;
            if (load_crc_start)
                r_crc_value <= POLY_INIT;  // Reset the CRC to the initial value
            else if (load_from_cascade)
                r_crc_value <= w_selected_cascade_output;  // Use pre-selected output
            else
                r_crc_value <= w_crc_acc;  // hold (takes the seed after reset)
        end
    )

    assign w_crc_acc = r_seed_pending ? POLY_INIT : r_crc_value;


    ////////////////////////////////////////////////////////////////////////////
    // Generate dataint_xor_shift_cascades dynamically based on DATA_WIDTH
    generate
        for (i = 0; i < CH; i++) begin : gen_xor_shift_cascade
            if (i == 0) begin : gen_xor_cascade_0
                dataint_crc_xor_shift_cascade #(
                    .CRC_WIDTH(CRC_WIDTH)
                ) dataint_crc_xor_shift_cascade_0 (
                    .block_input(w_crc_acc),
                    .poly(w_poly),
                    .data_input(w_block_data[i]),
                    .block_output(w_cascade[i])
                );
            end else begin : gen_xor_cascade_N
                dataint_crc_xor_shift_cascade #(
                    .CRC_WIDTH(CRC_WIDTH)
                ) dataint_crc_xor_shift_cascade_N (
                    .block_input(w_cascade[i-1]),
                    .poly(w_poly),
                    .data_input(w_block_data[i]),
                    .block_output(w_cascade[i])
                );
            end
        end
    endgenerate

    ////////////////////////////////////////////////////////////////////////////
    // CRC logic, reflections, and output muxing as before, adjusted for new generate blocks
    generate
        // FIX: Use explicit comparison for REFOUT
        if (REFOUT != 0) begin : gen_reflect_result
            for (idx = 0; idx < CW; idx = idx + 1) assign w_result[idx] = w_crc_acc[(CW-1)-idx];
        end else assign w_result = w_crc_acc;
    endgenerate

    // The final xor'd output
    assign w_result_xor = w_result ^ XOROUT;

    ////////////////////////////////////////////////////////////////////////////
    // flop the output path
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) crc <= 'b0;
        else if (load_crc_start) crc <= POLY_INIT;  // Reset the CRC to the initial value
        else crc <= w_result_xor;
    )



endmodule : dataint_crc

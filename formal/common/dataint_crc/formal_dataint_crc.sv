// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2025 sean galloway
//
// Formal wrapper for dataint_crc (yosys-compatible)
// Instantiates DUT and properties together.
// Focuses on reset behavior and basic CRC update flow.
// Run with: sby dataint_crc.sby

module formal_dataint_crc #(
    parameter int DATA_WIDTH = 8,
    parameter int CRC_WIDTH  = 8,
    parameter int REFIN      = 0,
    parameter int REFOUT     = 0
) (
    input logic                  clk,
    input logic                  rst_n,
    input logic                  load_crc_start,
    input logic                  load_from_cascade,
    input logic [DATA_WIDTH-1:0] data
);

    localparam int CHUNKS = DATA_WIDTH / 8;

    // Constrain POLY to CRC-8 polynomial (0x07)
    logic [CRC_WIDTH-1:0] POLY;
    assign POLY = 8'h07;

    // POLY_INIT: any constant. It was tied to 0x00 (CRC-8), and a zero seed
    // cannot tell "the accumulator starts at POLY_INIT" from "it starts at
    // 0" -- the difference rtl/common BUG-014's fix has to preserve.
    (* anyconst *) logic [CRC_WIDTH-1:0] POLY_INIT;

    // XOROUT = 0x00 for CRC-8
    logic [CRC_WIDTH-1:0] XOROUT;
    assign XOROUT = '0;

    // Cascade selector: select last stage (full data width)
    logic [CHUNKS-1:0] cascade_sel;
    assign cascade_sel = {{(CHUNKS-1){1'b0}}, 1'b1};

    // DUT output
    logic [CRC_WIDTH-1:0] crc;

    // Instantiate DUT
    dataint_crc #(
        .DATA_WIDTH(DATA_WIDTH),
        .CRC_WIDTH (CRC_WIDTH),
        .REFIN     (REFIN),
        .REFOUT    (REFOUT)
    ) dut (
        .POLY             (POLY),
        .POLY_INIT        (POLY_INIT),
        .XOROUT           (XOROUT),
        .clk              (clk),
        .rst_n            (rst_n),
        .load_crc_start   (load_crc_start),
        .load_from_cascade(load_from_cascade),
        .cascade_sel      (cascade_sel),
        .data             (data),
        .crc              (crc)
    );

    // =========================================================================
    // Formal infrastructure
    // =========================================================================
    reg [7:0] f_past_valid = 0;
    always @(posedge clk)
        f_past_valid <= f_past_valid + (f_past_valid < 8'hFF);

    // Assumptions: start in reset, release after 2 cycles
    initial assume (!rst_n);
    always @(posedge clk) begin
        if (f_past_valid >= 2) assume (rst_n);
    end

    // Constrain: load_crc_start and load_from_cascade are mutually exclusive
    always @(*) begin
        assume (!(load_crc_start && load_from_cascade));
    end

    // =========================================================================
    // Safety properties
    // =========================================================================

    // After reset, CRC output register clears to zero
    always @(posedge clk) begin
        if (f_past_valid > 0 && $past(!rst_n))
            ap_reset_crc_output: assert (crc == '0);
    end

    // After load_crc_start, CRC output becomes POLY_INIT on next cycle
    always @(posedge clk) begin
        if (f_past_valid > 0 && rst_n && $past(rst_n)) begin
            if ($past(load_crc_start))
                ap_load_crc_start: assert (crc == POLY_INIT);
        end
    end

    // CRC output is bounded (always valid width) - trivially true but
    // ensures synthesis does not widen
    always @(*) begin
        ap_crc_bounded: assert (crc <= {CRC_WIDTH{1'b1}});
    end

    // When not in reset and not loading, CRC still updates (not stuck)
    // We check that the output register is always driven
    // (no X propagation in formal)

    // After two consecutive load_crc_start pulses, CRC should be POLY_INIT
    always @(posedge clk) begin
        if (f_past_valid >= 2 && rst_n && $past(rst_n) && $past(rst_n, 2)) begin
            if ($past(load_crc_start) && $past(load_crc_start, 2))
                ap_double_load: assert (crc == POLY_INIT);
        end
    end

    // =========================================================================
    // Reference model: the accumulator as it was before rtl/common BUG-014,
    // with POLY_INIT as its ASYNCHRONOUS reset value. The DUT now resets the
    // register to 0 and applies the seed synchronously (r_seed_pending); the
    // output must match this model on every cycle, from reset onward.
    // =========================================================================
    logic [CRC_WIDTH-1:0] f_ref_acc;
    logic [CRC_WIDTH-1:0] f_ref_next;
    logic [CRC_WIDTH-1:0] f_ref_crc;

    // DATA_WIDTH = 8 here: one chunk, cascade_sel = 1, so the selected
    // cascade output is stage 0 over the reference accumulator.
    dataint_crc_xor_shift_cascade #(
        .CRC_WIDTH(CRC_WIDTH)
    ) f_ref_cascade (
        .block_input (f_ref_acc),
        .poly        (POLY),
        .data_input  (data[7:0]),
        .block_output(f_ref_next)
    );

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n)                 f_ref_acc <= POLY_INIT;
        else if (load_crc_start)    f_ref_acc <= POLY_INIT;
        else if (load_from_cascade) f_ref_acc <= f_ref_next;
    end

    // REFOUT = 0, XOROUT = 0 in this harness: the output stage is a copy.
    always @(posedge clk or negedge rst_n) begin
        if (!rst_n)              f_ref_crc <= '0;
        else if (load_crc_start) f_ref_crc <= POLY_INIT;
        else                     f_ref_crc <= f_ref_acc ^ XOROUT;
    end

    // The CRC output is cycle-identical to the async-seed reference.
    always @(*) begin
        ap_crc_matches_async_seed_ref: assert (crc == f_ref_crc);
    end

    // =========================================================================
    // Cover properties
    // =========================================================================

    // Cover: CRC computation - non-zero CRC after processing data
    always @(posedge clk) begin
        if (f_past_valid > 3 && rst_n && !load_crc_start)
            cp_nonzero_crc: cover (crc != '0);
    end

    // Cover: load_crc_start pulse
    always @(posedge clk) begin
        if (rst_n)
            cp_load_start: cover (load_crc_start);
    end

    // Cover: CRC changes between cycles (computation active)
    always @(posedge clk) begin
        if (f_past_valid > 0 && rst_n && $past(rst_n))
            cp_crc_changes: cover (crc != $past(crc));
    end

    // Cover: a nonzero seed reaches the output straight from reset, with no
    // load_crc_start (the path BUG-014's fix re-implements)
    always @(posedge clk) begin
        if (f_past_valid > 1 && rst_n && $past(rst_n) && !$past(rst_n, 2)
            && !$past(load_crc_start) && !$past(load_from_cascade))
            cp_seed_from_reset: cover (crc == POLY_INIT && POLY_INIT != '0);
    end

    // Cover: load_from_cascade active
    always @(posedge clk) begin
        if (rst_n)
            cp_load_cascade: cover (load_from_cascade);
    end

endmodule

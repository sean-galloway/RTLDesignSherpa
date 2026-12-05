// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2025 sean galloway
//
// Formal verification wrapper for math_bf16_fma
//
// Verifies structural IEEE 754 properties for BF16 fused multiply-add:
//   result = (a * b) + c   where a,b are BF16 and c is FP32
//
// Properties verified:
//   - Special value handling (zero, infinity, NaN)
//   - NaN propagation from any input
//   - Invalid operations (0*inf, inf + (-inf))
//   - c passthrough when product is zero
//   - Known test vectors
//   - Flag consistency

`timescale 1ns / 1ps

module formal_math_bf16_fma #(
    // Mirrors the DUT parameter; the .sby *_ieee tasks set it to 1.
    parameter int IEEE_UNDERFLOW = 0
) (
    input logic clk
);

    // =========================================================================
    // Free inputs
    // =========================================================================
    (* anyconst *) logic [15:0] a;   // BF16
    (* anyconst *) logic [15:0] b;   // BF16
    (* anyconst *) logic [31:0] c;   // FP32

    // =========================================================================
    // DUT instantiation
    // =========================================================================
    logic [31:0] result;
    logic        overflow, underflow, invalid;

    math_bf16_fma #(.IEEE_UNDERFLOW(IEEE_UNDERFLOW)) dut (
        .i_a         (a),
        .i_b         (b),
        .i_c         (c),
        .ow_result   (result),
        .ow_overflow (overflow),
        .ow_underflow(underflow),
        .ow_invalid  (invalid)
    );

    // =========================================================================
    // BF16 field extraction
    // =========================================================================
    wire        sign_a  = a[15];
    wire [7:0]  exp_a   = a[14:7];
    wire [6:0]  mant_a  = a[6:0];

    wire        sign_b  = b[15];
    wire [7:0]  exp_b   = b[14:7];
    wire [6:0]  mant_b  = b[6:0];

    // FP32 field extraction
    wire        sign_c   = c[31];
    wire [7:0]  exp_c    = c[30:23];
    wire [22:0] mant_c   = c[22:0];

    wire        sign_r   = result[31];
    wire [7:0]  exp_r    = result[30:23];
    wire [22:0] mant_r   = result[22:0];

    // BF16 special value classification
    wire a_is_zero     = (exp_a == 8'h00) && (mant_a == 7'h00);
    wire b_is_zero     = (exp_b == 8'h00) && (mant_b == 7'h00);
    wire a_is_subnorm  = (exp_a == 8'h00) && (mant_a != 7'h00);
    wire b_is_subnorm  = (exp_b == 8'h00) && (mant_b != 7'h00);
    wire a_is_inf      = (exp_a == 8'hFF) && (mant_a == 7'h00);
    wire b_is_inf      = (exp_b == 8'hFF) && (mant_b == 7'h00);
    wire a_is_nan      = (exp_a == 8'hFF) && (mant_a != 7'h00);
    wire b_is_nan      = (exp_b == 8'hFF) && (mant_b != 7'h00);
    wire a_eff_zero    = a_is_zero || a_is_subnorm;
    wire b_eff_zero    = b_is_zero || b_is_subnorm;
    wire a_is_normal   = !a_eff_zero && !a_is_inf && !a_is_nan;
    wire b_is_normal   = !b_eff_zero && !b_is_inf && !b_is_nan;

    // FP32 special value classification
    wire c_is_zero     = (exp_c == 8'h00) && (mant_c == 23'h0);
    wire c_is_subnorm  = (exp_c == 8'h00) && (mant_c != 23'h0);
    wire c_is_inf      = (exp_c == 8'hFF) && (mant_c == 23'h0);
    wire c_is_nan      = (exp_c == 8'hFF) && (mant_c != 23'h0);
    wire c_eff_zero    = c_is_zero || c_is_subnorm;
    wire c_is_normal   = !c_eff_zero && !c_is_inf && !c_is_nan;

    // Result classification (FP32)
    wire r_is_zero     = (exp_r == 8'h00) && (mant_r == 23'h0);
    wire r_is_inf      = (exp_r == 8'hFF) && (mant_r == 23'h0);
    wire r_is_nan      = (exp_r == 8'hFF) && (mant_r != 23'h0);

    // Derived flags
    wire any_nan       = a_is_nan || b_is_nan || c_is_nan;
    wire prod_sign     = sign_a ^ sign_b;
    wire prod_is_inf   = a_is_inf || b_is_inf;
    wire prod_is_zero  = a_eff_zero || b_eff_zero;
    wire invalid_mul   = (a_eff_zero && b_is_inf) || (b_eff_zero && a_is_inf);
    wire invalid_add   = prod_is_inf && c_is_inf && (prod_sign != sign_c);

    // =========================================================================
    // Property 1: NaN propagation -- any NaN input produces NaN
    // =========================================================================
    always @(posedge clk) begin
        if (any_nan) begin
            p_nan_propagation: assert (r_is_nan);
        end
    end

    // =========================================================================
    // Property 2: Invalid multiply (0 * inf) produces NaN
    // =========================================================================
    always @(posedge clk) begin
        if (invalid_mul && !any_nan) begin
            p_invalid_mul_nan: assert (r_is_nan);
            p_invalid_mul_flag: assert (invalid);
        end
    end

    // =========================================================================
    // Property 3: Invalid add (inf + (-inf)) produces NaN
    // =========================================================================
    always @(posedge clk) begin
        if (invalid_add && !any_nan && !invalid_mul) begin
            p_invalid_add_nan: assert (r_is_nan);
            p_invalid_add_flag: assert (invalid);
        end
    end

    // =========================================================================
    // Property 4: 0 * b + c = c (product zero, c passthrough)
    // When a is zero and c is a normal FP32 value
    // =========================================================================
    always @(posedge clk) begin
        if (a_is_zero && b_is_normal && c_is_normal) begin
            p_zero_a_passthrough: assert (result == c);
        end
    end

    // =========================================================================
    // Property 5: a * 0 + c = c (product zero, c passthrough)
    // =========================================================================
    always @(posedge clk) begin
        if (b_is_zero && a_is_normal && c_is_normal) begin
            p_zero_b_passthrough: assert (result == c);
        end
    end

    // =========================================================================
    // Property 6: Product infinity propagation
    // inf * normal + normal = inf (with product sign)
    // =========================================================================
    always @(posedge clk) begin
        if (a_is_inf && b_is_normal && !c_is_inf && !c_is_nan) begin
            p_inf_a_result: assert (r_is_inf);
            p_inf_a_sign: assert (sign_r == prod_sign);
        end
        if (b_is_inf && a_is_normal && !c_is_inf && !c_is_nan) begin
            p_inf_b_result: assert (r_is_inf);
            p_inf_b_sign: assert (sign_r == prod_sign);
        end
    end

    // =========================================================================
    // Property 7: Addend infinity propagation
    // normal * normal + inf = inf (with c sign)
    // =========================================================================
    always @(posedge clk) begin
        if (a_is_normal && b_is_normal && c_is_inf) begin
            p_inf_c_result: assert (r_is_inf);
            p_inf_c_sign: assert (sign_r == sign_c);
        end
    end

    // =========================================================================
    // Property 8: Both products and addend zero
    // 0 * 0 + 0 = 0
    // =========================================================================
    always @(posedge clk) begin
        if (prod_is_zero && c_eff_zero && !any_nan && !prod_is_inf) begin
            p_all_zero: assert (r_is_zero);
        end
    end

    // =========================================================================
    // Property 9: Known test vector: 1.0 * 1.0 + 0.0 = 1.0
    // BF16 1.0 = 0x3F80, FP32 0.0 = 0x00000000, FP32 1.0 = 0x3F800000
    // =========================================================================
    always @(posedge clk) begin
        if (a == 16'h3F80 && b == 16'h3F80 && c == 32'h00000000) begin
            p_one_times_one_plus_zero: assert (result == 32'h3F800000);
        end
    end

    // =========================================================================
    // Property 10: Known test vector: 1.0 * 1.0 + 1.0 = 2.0
    // FP32 1.0 = 0x3F800000, FP32 2.0 = 0x40000000
    // =========================================================================
    always @(posedge clk) begin
        if (a == 16'h3F80 && b == 16'h3F80 && c == 32'h3F800000) begin
            p_one_times_one_plus_one: assert (result == 32'h40000000);
        end
    end

    // =========================================================================
    // Property 11: Known test vector: 2.0 * 3.0 + 0.0 = 6.0
    // BF16 2.0 = 0x4000, BF16 3.0 = 0x4040
    // FP32 6.0 = 0x40C00000
    // =========================================================================
    always @(posedge clk) begin
        if (a == 16'h4000 && b == 16'h4040 && c == 32'h00000000) begin
            p_two_times_three_plus_zero: assert (result == 32'h40C00000);
        end
    end

    // =========================================================================
    // Property 12: Overflow flag consistency
    // =========================================================================
    always @(posedge clk) begin
        if (overflow) begin
            p_overflow_implies_inf: assert (r_is_inf);
        end
    end

    // =========================================================================
    // Property 13: Underflow flag consistency
    // =========================================================================
    always @(posedge clk) begin
        if (underflow) begin
            p_underflow_implies_zero: assert (r_is_zero);
        end
    end

    // =========================================================================
    // Property 14: Invalid flag consistency
    // =========================================================================
    always @(posedge clk) begin
        if (invalid) begin
            p_invalid_implies_nan: assert (r_is_nan);
        end
    end

    // =========================================================================
    // Property 15: Flags mutually exclusive
    // =========================================================================
    always @(posedge clk) begin
        p_flags_exclusive: assert ((overflow + underflow + invalid) <= 1);
    end

    // =========================================================================
    // Property 16: Result exponent validity for normal results
    // FP32 normal: exp in [1, 254]
    //
    // The c_eff_zero path now properly handles product overflow (saturates to
    // infinity) and product underflow (saturates to zero), so no exclusions
    // are needed.
    // =========================================================================
    always @(posedge clk) begin
        if (!r_is_zero && !r_is_inf && !r_is_nan && !overflow && !underflow && !invalid
            && !prod_is_zero) begin
            p_normal_exp_range: assert (exp_r >= 8'h01 && exp_r <= 8'hFE);
        end
    end

    // =========================================================================
    // Property 16b: c=0 with product overflow produces infinity
    // When c is effectively zero and the product overflows, the result must
    // be infinity (not garbage from truncated exponent bits).
    // =========================================================================
    always @(posedge clk) begin
        if (c_eff_zero && a_is_normal && b_is_normal && !any_nan && overflow) begin
            p_c_zero_prod_overflow_inf: assert (r_is_inf);
            p_c_zero_prod_overflow_sign: assert (sign_r == prod_sign);
        end
    end

    // =========================================================================
    // Property 16c: c=0 with product underflow produces zero
    // When c is effectively zero and the product underflows, the result must
    // be zero (not garbage from raw product bits).
    // =========================================================================
    always @(posedge clk) begin
        if (c_eff_zero && a_is_normal && b_is_normal && !any_nan && underflow) begin
            p_c_zero_prod_underflow_zero: assert (r_is_zero);
        end
    end

    // =========================================================================
    // Property 17: product underflow contract (IEEE_UNDERFLOW)
    // Product underflow, computed here independently of the DUT: both operands
    // normal and the normalized product exponent below 1 (|a*b| < 2^-126).
    // =========================================================================
    wire [15:0]        f_pm = {1'b1, mant_a} * {1'b1, mant_b};
    wire signed [10:0] f_pe = $signed({3'b0, exp_a}) + $signed({3'b0, exp_b}) - 11'sd127
                              + $signed({10'b0, f_pm[15]});
    wire               f_prod_uf = a_is_normal && b_is_normal && (f_pe < 11'sd1);

    always @(posedge clk) begin
        if (IEEE_UNDERFLOW == 0) begin
            // alu-infer contract: the underflowed product counts as zero
            if (f_prod_uf && c_is_normal) begin
                p_uf0_passthrough: assert (result == c && !underflow);
            end
            if (f_prod_uf && c_eff_zero) begin
                p_uf0_c_zero_sign: assert (result == {sign_c, 31'h0} && !underflow);
            end
        end else begin
            // IEEE 754 (FTZ in/out): product + 0 = product, flushed, flagged
            if (f_prod_uf && c_eff_zero) begin
                p_uf1_c_zero_flush: assert (result == {prod_sign, 31'h0} && underflow);
            end
            // A product below half an ULP of c cannot move it under RNE:
            // |a*b| < 2^-126 and exp_c >= 50 puts c's half-ULP at >= 2^-101.
            if (f_prod_uf && c_is_normal && exp_c >= 8'd50) begin
                p_uf1_negligible: assert (result == c);
            end
            // Exact sum, no rounding: (2^-126) * (2^(exp_b-127)) + 2^-126, i.e.
            // a = min normal, b a power of two in [2^-23, 2^-2]. The product is
            // 2^(exp_b-104) ULPs of c, so the result is c plus that many ULPs.
            // This pins the alignment to the product's TRUE exponent (-22..-1).
            if (a == 16'h0080 && !sign_b && mant_b == 7'h0 && exp_b >= 8'd104 && exp_b <= 8'd125
                && c == 32'h00800000) begin
                p_uf1_exact_align: assert (result == 32'h00800000 + (32'd1 << (exp_b - 8'd104)));
            end
            if (f_prod_uf && c_is_normal) begin
                p_uf1_no_ovf: assert (!overflow && !invalid && !r_is_inf && !r_is_nan);
            end
        end
    end

    // =========================================================================
    // Cover properties
    // =========================================================================
    always @(posedge clk) begin
        // Normal FMA operation
        c_normal_fma: cover (a_is_normal && b_is_normal && c_is_normal &&
                             !overflow && !underflow && !invalid);

        // Product zero, c passthrough
        c_zero_product: cover (prod_is_zero && c_is_normal);

        // NaN result
        c_nan_result: cover (r_is_nan);

        // Overflow
        c_overflow: cover (overflow);

        // Underflow
        c_underflow: cover (underflow);

        // Invalid (0 * inf)
        c_invalid_mul: cover (invalid_mul && !any_nan);

        // Product inf + c normal
        c_inf_product: cover (prod_is_inf && c_is_normal && !invalid_mul);

        // Product underflow with a normal addend; under IEEE_UNDERFLOW=1 the
        // tiny product must be able to change the result
        c_prod_uf: cover (f_prod_uf && c_is_normal);
        if (IEEE_UNDERFLOW != 0) begin
            c_prod_uf_moves_c: cover (f_prod_uf && c_is_normal && result != c);
            c_prod_uf_flush: cover (f_prod_uf && c_is_normal && underflow);
        end
    end

endmodule

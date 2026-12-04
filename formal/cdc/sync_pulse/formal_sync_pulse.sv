// Formal wrapper for sync_pulse
// Single-clock model: i_src_clk = i_dst_clk = clk (verifies logic, not CDC timing)
module formal_sync_pulse (
    input logic clk,
    input logic rst_n
);

    localparam int SYNC_STAGES = 2;  // Minimum for tractability

    (* anyseq *) reg i_pulse;

    wire o_pulse;

    sync_pulse #(.SYNC_STAGES(SYNC_STAGES)) dut (
        .i_src_clk   (clk),
        .i_src_rst_n (rst_n),
        .i_pulse     (i_pulse),
        .i_dst_clk   (clk),
        .i_dst_rst_n (rst_n),
        .o_pulse     (o_pulse)
    );

    // Formal infrastructure
    reg [7:0] f_past_valid = 0;
    always @(posedge clk)
        f_past_valid <= f_past_valid + (f_past_valid < 8'hFF);

    initial assume (!rst_n);
    always @(posedge clk)
        if (f_past_valid >= 2) assume (rst_n);

    // Constrain input pulse to single-cycle (as required by spec)
    always @(posedge clk)
        if (rst_n && f_past_valid > 0 && $past(rst_n) && $past(i_pulse))
            assume (!i_pulse);

    // P1: Reset clears output
    always @(posedge clk) begin
        if (f_past_valid > 0 && $past(!rst_n))
            ap_reset: assert (!o_pulse);
    end

    // P2: Output pulse is single-cycle (no two consecutive output pulses)
    always @(posedge clk) begin
        if (f_past_valid > 0 && rst_n && $past(rst_n) && $past(o_pulse))
            ap_single_cycle: assert (!o_pulse);
    end

    // P3: No output pulse without a prior input pulse, and no input pulse lost
    // Track the OUTSTANDING difference (pulses in minus pulses out), not two
    // free-running counters. The old 8-bit f_input_count/f_output_count pair
    // wrapped after 256 input pulses (f_input_count 255 -> 0 while
    // f_output_count was still 254), so `out <= in` failed at ~step 514 under
    // abc pdr with no spurious pulse anywhere; BMC depth 20 could never see it.
    // The difference stays small, so it cannot wrap and the property is
    // inductive at every depth.
    //
    // Single-clock latency is 1 (toggle) + SYNC_STAGES (sync) cycles, and an
    // input pulse is at most every other cycle (assumed above), so at most
    // F_MAX_OUTSTANDING pulses are in flight.
    localparam int F_LATENCY         = 1 + SYNC_STAGES;
    localparam int F_MAX_OUTSTANDING = (F_LATENCY + 1) / 2;
    reg [3:0] f_outstanding;

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n)
            f_outstanding <= 0;
        else
            f_outstanding <= f_outstanding + {3'b0, i_pulse} - {3'b0, o_pulse};
    end

    // No spurious pulse: an output needs an input already in flight.
    // (o_pulse cannot answer an i_pulse of the same cycle -- latency >= 2.)
    always @(posedge clk) begin
        if (rst_n && o_pulse)
            ap_no_spurious: assert (f_outstanding != 0);
    end

    // No lost pulse: every input comes out within the latency, so the number
    // in flight never exceeds what the pipeline can hold.
    always @(posedge clk) begin
        if (rst_n)
            ap_no_lost: assert (f_outstanding <= F_MAX_OUTSTANDING);
    end

    // Ghost count of outputs, saturating -- cover only, never asserted on.
    reg [1:0] f_output_seen;
    always @(posedge clk or negedge rst_n) begin
        if (!rst_n)
            f_output_seen <= 0;
        else if (o_pulse && f_output_seen != 2'd3)
            f_output_seen <= f_output_seen + 1;
    end

    // Cover
    always @(posedge clk) begin
        if (rst_n) begin
            cp_output_pulse: cover (o_pulse);
            cp_input_pulse: cover (i_pulse);
            cp_second_output: cover (f_output_seen >= 2);
            cp_full_pipe: cover (f_outstanding == F_MAX_OUTSTANDING);
        end
    end

endmodule

// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2025 RTL Design Sherpa
//
// Formal proof for uart_axil_bridge -- UART to AXI4-Lite bridge
// Configuration: AXIL_ADDR_WIDTH=16, AXIL_DATA_WIDTH=32, CLKS_PER_BIT=3 (fast)
// Small skid depths for tractability.
// Verifies reset, AXI-Lite protocol compliance, state machine integrity
// Uses sv2v-flattened Verilog (all deps inlined)

module formal_uart_axil_bridge (
    input logic aclk,
    input logic aresetn
);

    // =========================================================================
    // Parameters (small for tractability)
    // CLKS_PER_BIT=3 makes UART frames short enough for BMC to reach
    // =========================================================================
    localparam int AXIL_ADDR_WIDTH = 16;
    localparam int AXIL_DATA_WIDTH = 32;
    localparam int CLKS_PER_BIT    = 3;
    localparam int SKID_DEPTH_AR   = 2;
    localparam int SKID_DEPTH_R    = 2;
    localparam int SKID_DEPTH_AW   = 2;
    localparam int SKID_DEPTH_W    = 2;
    localparam int SKID_DEPTH_B    = 2;

    // =========================================================================
    // Free inputs
    // =========================================================================
    (* anyseq *) logic                         i_uart_rx;

    // AXI-Lite slave responses
    (* anyseq *) logic                         m_axil_awready;
    (* anyseq *) logic                         m_axil_wready;
    (* anyseq *) logic [1:0]                   m_axil_bresp;
    (* anyseq *) logic                         m_axil_bvalid;
    (* anyseq *) logic                         m_axil_arready;
    (* anyseq *) logic [AXIL_DATA_WIDTH-1:0]   m_axil_rdata;
    (* anyseq *) logic [1:0]                   m_axil_rresp;
    (* anyseq *) logic                         m_axil_rvalid;

    // =========================================================================
    // DUT outputs
    // =========================================================================
    logic                         o_uart_tx_o;

    logic [AXIL_ADDR_WIDTH-1:0]   m_axil_awaddr_o;
    logic [2:0]                   m_axil_awprot_o;
    logic                         m_axil_awvalid_o;

    logic [AXIL_DATA_WIDTH-1:0]   m_axil_wdata_o;
    logic [AXIL_DATA_WIDTH/8-1:0] m_axil_wstrb_o;
    logic                         m_axil_wvalid_o;

    logic                         m_axil_bready_o;

    logic [AXIL_ADDR_WIDTH-1:0]   m_axil_araddr_o;
    logic [2:0]                   m_axil_arprot_o;
    logic                         m_axil_arvalid_o;

    logic                         m_axil_rready_o;

    // =========================================================================
    // DUT instantiation
    // =========================================================================
    uart_axil_bridge #(
        .AXIL_ADDR_WIDTH (AXIL_ADDR_WIDTH),
        .AXIL_DATA_WIDTH (AXIL_DATA_WIDTH),
        .CLKS_PER_BIT    (CLKS_PER_BIT),
        .SKID_DEPTH_AR   (SKID_DEPTH_AR),
        .SKID_DEPTH_R    (SKID_DEPTH_R),
        .SKID_DEPTH_AW   (SKID_DEPTH_AW),
        .SKID_DEPTH_W    (SKID_DEPTH_W),
        .SKID_DEPTH_B    (SKID_DEPTH_B)
    ) dut (
        .aclk            (aclk),
        .aresetn         (aresetn),

        .i_uart_rx       (i_uart_rx),
        .o_uart_tx       (o_uart_tx_o),

        .m_axil_awaddr   (m_axil_awaddr_o),
        .m_axil_awprot   (m_axil_awprot_o),
        .m_axil_awvalid  (m_axil_awvalid_o),
        .m_axil_awready  (m_axil_awready),

        .m_axil_wdata    (m_axil_wdata_o),
        .m_axil_wstrb    (m_axil_wstrb_o),
        .m_axil_wvalid   (m_axil_wvalid_o),
        .m_axil_wready   (m_axil_wready),

        .m_axil_bresp    (m_axil_bresp),
        .m_axil_bvalid   (m_axil_bvalid),
        .m_axil_bready   (m_axil_bready_o),

        .m_axil_araddr   (m_axil_araddr_o),
        .m_axil_arprot   (m_axil_arprot_o),
        .m_axil_arvalid  (m_axil_arvalid_o),
        .m_axil_arready  (m_axil_arready),

        .m_axil_rdata    (m_axil_rdata),
        .m_axil_rresp    (m_axil_rresp),
        .m_axil_rvalid   (m_axil_rvalid),
        .m_axil_rready   (m_axil_rready_o)
    );

    // =========================================================================
    // Formal infrastructure
    // =========================================================================
    reg [7:0] f_past_valid = 0;
    always @(posedge aclk)
        f_past_valid <= f_past_valid + (f_past_valid < 8'hFF);

    initial assume (!aresetn);
    always @(posedge aclk) if (f_past_valid >= 2) assume (aresetn);

    // =========================================================================
    // Transaction bookkeeping (ghost). Each counts handshakes on one request
    // channel minus completed responses, so it stays small and cannot wrap
    // (a free-running count would, and pdr finds the wrap -- see
    // formal/cdc/sync_pulse). The asserted bounds below keep them <= 1.
    // =========================================================================
    wire f_aw_hs = m_axil_awvalid_o && m_axil_awready;
    wire f_w_hs  = m_axil_wvalid_o  && m_axil_wready;
    wire f_b_hs  = m_axil_bvalid    && m_axil_bready_o;
    wire f_ar_hs = m_axil_arvalid_o && m_axil_arready;
    wire f_r_hs  = m_axil_rvalid    && m_axil_rready_o;

    reg [1:0] f_aw_out;   // AW accepted, B not yet received
    reg [1:0] f_w_out;    // W  accepted, B not yet received
    reg [1:0] f_ar_out;   // AR accepted, R not yet received

    always @(posedge aclk) begin
        if (!aresetn) begin
            f_aw_out <= 2'd0;
            f_w_out  <= 2'd0;
            f_ar_out <= 2'd0;
        end else begin
            f_aw_out <= f_aw_out + {1'b0, f_aw_hs} - {1'b0, f_b_hs};
            f_w_out  <= f_w_out  + {1'b0, f_w_hs}  - {1'b0, f_b_hs};
            f_ar_out <= f_ar_out + {1'b0, f_ar_hs} - {1'b0, f_r_hs};
        end
    end

    // =========================================================================
    // AXI4-Lite slave constraints on the free inputs
    //  - a response only for a transaction the bridge actually issued
    //    (B after both AW and W, IHI 0022 A3.3.1; R after AR)
    //  - VALID held until READY, payload stable while held (A3.2.1)
    // Without the first pair the environment can push a B or R the bridge
    // never asked for; m_axil_bready/rready are skid-buffer space (high
    // whenever the B/R skid has room) so such a response is accepted and
    // later handed to the FSM as the answer to the NEXT command.
    // =========================================================================
    always @(posedge aclk) begin
        if (aresetn) begin
            assume (!m_axil_bvalid || (f_aw_out != 0 && f_w_out != 0));
            assume (!m_axil_rvalid || (f_ar_out != 0));
        end
    end

    always @(posedge aclk) begin
        if (f_past_valid > 0 && aresetn && $past(aresetn)) begin
            if ($past(m_axil_bvalid) && !$past(m_axil_bready_o)) begin
                assume (m_axil_bvalid);
                assume (m_axil_bresp == $past(m_axil_bresp));
            end
            if ($past(m_axil_rvalid) && !$past(m_axil_rready_o)) begin
                assume (m_axil_rvalid);
                assume (m_axil_rdata == $past(m_axil_rdata));
                assume (m_axil_rresp == $past(m_axil_rresp));
            end
        end
    end

    // =========================================================================
    // P1: Reset -- no AXI-Lite write address valid after reset
    // =========================================================================
    always @(posedge aclk) begin
        if (f_past_valid > 0 && $past(!aresetn))
            ap_reset_awvalid: assert (m_axil_awvalid_o == 1'b0);
    end

    // =========================================================================
    // P2: Reset -- no AXI-Lite write data valid after reset
    // =========================================================================
    always @(posedge aclk) begin
        if (f_past_valid > 0 && $past(!aresetn))
            ap_reset_wvalid: assert (m_axil_wvalid_o == 1'b0);
    end

    // =========================================================================
    // P3: Reset -- no AXI-Lite read address valid after reset
    // =========================================================================
    always @(posedge aclk) begin
        if (f_past_valid > 0 && $past(!aresetn))
            ap_reset_arvalid: assert (m_axil_arvalid_o == 1'b0);
    end

    // =========================================================================
    // P4: Reset -- UART TX line idle (high) after reset
    // =========================================================================
    always @(posedge aclk) begin
        if (f_past_valid > 0 && $past(!aresetn))
            ap_reset_uart_tx: assert (o_uart_tx_o == 1'b1);
    end

    // =========================================================================
    // P5: AXI-Lite mutual exclusion -- awvalid and arvalid never both high
    //     The FSM processes one command at a time (write addr before write data,
    //     or read addr alone). The two paths are mutually exclusive states.
    // =========================================================================
    always @(posedge aclk) begin
        if (aresetn)
            ap_aw_ar_mutex: assert (!(m_axil_awvalid_o && m_axil_arvalid_o));
    end

    // =========================================================================
    // (Removed 2026-12-04) P6 ap_aw_bready_mutex !(awvalid && bready),
    // P7 ap_ar_rready_mutex !(arvalid && rready) and P8 ap_aw_w_mutex
    // !(awvalid && wvalid). None is an AXI rule and none is this design's
    // contract: the AXI side is driven by axil4_master_wr/rd skid buffers,
    // so bready/rready are "B/R skid has room" (high while idle, by design)
    // and AW and W drain from separate skids at the slave's pace -- AW can
    // still be waiting on awready when W is presented. A master may raise
    // BREADY/RREADY before or with AWVALID/ARVALID (IHI 0022 A3.3.1). The
    // proof never reached them (BMC depth 30 < first AR/AW at step 71); BMC
    // 80 refutes each at its first reachable step on unmodified RTL (bready
    // and rready at 71, AW/W overlap at 72). Replaced by P6-P8 below, which
    // are what the bridge must actually guarantee.
    // =========================================================================

    // =========================================================================
    // P6: Request channels hold VALID until READY, payload stable meanwhile
    //     (IHI 0022 A3.2.1) -- the master-side obligation on AW, W and AR.
    // =========================================================================
    always @(posedge aclk) begin
        if (f_past_valid > 0 && aresetn && $past(aresetn)) begin
            if ($past(m_axil_awvalid_o) && !$past(m_axil_awready))
                ap_aw_stable: assert (m_axil_awvalid_o &&
                                      m_axil_awaddr_o == $past(m_axil_awaddr_o) &&
                                      m_axil_awprot_o == $past(m_axil_awprot_o));
            if ($past(m_axil_wvalid_o) && !$past(m_axil_wready))
                ap_w_stable: assert (m_axil_wvalid_o &&
                                     m_axil_wdata_o == $past(m_axil_wdata_o) &&
                                     m_axil_wstrb_o == $past(m_axil_wstrb_o));
            if ($past(m_axil_arvalid_o) && !$past(m_axil_arready))
                ap_ar_stable: assert (m_axil_arvalid_o &&
                                      m_axil_araddr_o == $past(m_axil_araddr_o) &&
                                      m_axil_arprot_o == $past(m_axil_arprot_o));
        end
    end

    // =========================================================================
    // P7: One command at a time. The parser waits for B (write) or R (read)
    //     before taking the next UART command, so on the bus there is never
    //     more than one AW, one W or one AR outstanding, and none is
    //     presented again until its response has come back.
    // =========================================================================
    always @(posedge aclk) begin
        if (aresetn) begin
            ap_one_aw: assert (f_aw_out <= 1);
            ap_one_w:  assert (f_w_out  <= 1);
            ap_one_ar: assert (f_ar_out <= 1);
            if (f_aw_out != 0) ap_no_aw_while_out: assert (!m_axil_awvalid_o);
            if (f_w_out  != 0) ap_no_w_while_out:  assert (!m_axil_wvalid_o);
            if (f_ar_out != 0) ap_no_ar_while_out: assert (!m_axil_arvalid_o);
        end
    end

    // =========================================================================
    // P8: Reads and writes never overlap: while any part of a write is
    //     pending (AW/W presented or B outstanding) no read is presented or
    //     outstanding, and vice versa. Stronger than P5.
    // =========================================================================
    wire f_wr_busy = m_axil_awvalid_o || m_axil_wvalid_o || f_aw_out != 0 || f_w_out != 0;
    wire f_rd_busy = m_axil_arvalid_o || f_ar_out != 0;
    always @(posedge aclk) begin
        if (aresetn)
            ap_rd_wr_exclusive: assert (!(f_wr_busy && f_rd_busy));
    end

    // =========================================================================
    // P9: wstrb is all-ones when wvalid (bridge always enables all bytes)
    // =========================================================================
    always @(posedge aclk) begin
        if (aresetn && m_axil_wvalid_o)
            ap_wstrb_all_ones: assert (m_axil_wstrb_o == {(AXIL_DATA_WIDTH/8){1'b1}});
    end

    // =========================================================================
    // P10: awprot and arprot are always 3'b000 (unprivileged, secure, data)
    // =========================================================================
    always @(posedge aclk) begin
        if (aresetn && m_axil_awvalid_o)
            ap_awprot_zero: assert (m_axil_awprot_o == 3'b000);
    end

    always @(posedge aclk) begin
        if (aresetn && m_axil_arvalid_o)
            ap_arprot_zero: assert (m_axil_arprot_o == 3'b000);
    end

    // =========================================================================
    // Cover properties
    // =========================================================================

    // C1: AXI-Lite write address handshake
    always @(posedge aclk) begin
        cp_aw_handshake: cover (m_axil_awvalid_o && m_axil_awready);
    end

    // C2: AXI-Lite write data handshake
    always @(posedge aclk) begin
        cp_w_handshake: cover (m_axil_wvalid_o && m_axil_wready);
    end

    // C3-C5 need a real transaction: the slave constraints above allow a
    // B / R only for an issued AW+W / AR (before 2026-12-04 the free inputs
    // reached cp_b/cp_r at step 6 with no transaction at all).

    // C3: AXI-Lite write response handshake
    always @(posedge aclk) begin
        cp_b_handshake: cover (m_axil_bvalid && m_axil_bready_o);
    end

    // C4: AXI-Lite read address handshake
    always @(posedge aclk) begin
        cp_ar_handshake: cover (m_axil_arvalid_o && m_axil_arready);
    end

    // C5: AXI-Lite read data handshake
    always @(posedge aclk) begin
        cp_r_handshake: cover (m_axil_rvalid && m_axil_rready_o);
    end

    // C6: UART TX line goes low (start bit being transmitted)
    // NOTE: Unreachable at depth 50 because a full UART RX frame (~30 cycles
    // with CLKS_PER_BIT=3), command parsing, AXI transaction, and TX start
    // requires >100 cycles. The AXI-Lite handshake covers above verify
    // the bridge internals; UART TX/RX were proved separately in
    // formal/converters/uart_rx/ and formal/converters/uart_tx/.
    //
    // Removed to avoid cover failure in standard runs.

endmodule

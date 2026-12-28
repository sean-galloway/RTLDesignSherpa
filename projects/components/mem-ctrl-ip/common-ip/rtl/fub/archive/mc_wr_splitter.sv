// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_wr_splitter
// Purpose: FSM-free write-side splitter. Chops the host AW burst into DFI-burst
//          sized sub-commands (via mc_axi_burst_chopper) and re-frames the W
//          stream so each sub-command sees exactly one WLAST at its AXI_BEATS_PER_BURST
//          boundary. This is the request-side transform only: the B channel is
//          NOT here - sub-burst B responses are consolidated to one host B by
//          mc_wr_aggregator on the return path.
//
//          The WLAST re-frame is the key correctness point. It is driven purely
//          off the W handshake (a AXI_BEATS_PER_BURST down-counter), NOT off the AW
//          side. The old shared axi_master_wr_splitter tied WLAST to a beat
//          budget set by its AW FSM, which desynced from the W stream when a
//          host burst split into many single-beat DRAM bursts (e.g. x16), so
//          most sub-bursts never got a WLAST and the write-data CAM never
//          delimited them. Counting the W stream directly makes the framing
//          exact for any AXI_BEATS_PER_BURST, including 1.
//
// Documentation: docs/uarch/PUMICE_AXI4_IFC_UARCH.md
`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_wr_splitter #(
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_ADDR_WIDTH = 32,
    parameter int AXI_DATA_WIDTH = 64,
    parameter int AXI_USER_WIDTH = 1,
    parameter int AXI_BEATS_PER_BURST    = 1,   // AXI beats per DFI burst (power of 2)
    // Derived
    parameter int IW = AXI_ID_WIDTH,
    parameter int AW = AXI_ADDR_WIDTH,
    parameter int DW = AXI_DATA_WIDTH,
    parameter int UW = AXI_USER_WIDTH,
    parameter int SW = AXI_DATA_WIDTH / 8
) (
    input  logic              aclk,
    input  logic              aresetn,

    // ---- host AW/W in ------------------------------------------------------
    input  logic [IW-1:0]     fub_awid,
    input  logic [AW-1:0]     fub_awaddr,
    input  logic [7:0]        fub_awlen,
    input  logic [2:0]        fub_awsize,
    input  logic [1:0]        fub_awburst,
    input  logic              fub_awlock,
    input  logic [3:0]        fub_awcache,
    input  logic [2:0]        fub_awprot,
    input  logic [3:0]        fub_awqos,
    input  logic [3:0]        fub_awregion,
    input  logic [UW-1:0]     fub_awuser,
    input  logic              fub_awvalid,
    output logic              fub_awready,
    input  logic [DW-1:0]     fub_wdata,
    input  logic [SW-1:0]     fub_wstrb,
    input  logic              fub_wlast,
    input  logic [UW-1:0]     fub_wuser,
    input  logic              fub_wvalid,
    output logic              fub_wready,

    // ---- sub-command AW/W out (to intake) ---------------------------------
    output logic [IW-1:0]     m_awid,
    output logic [AW-1:0]     m_awaddr,
    output logic [7:0]        m_awlen,
    output logic [2:0]        m_awsize,
    output logic [1:0]        m_awburst,
    output logic              m_awlock,
    output logic [3:0]        m_awcache,
    output logic [2:0]        m_awprot,
    output logic [3:0]        m_awqos,
    output logic [3:0]        m_awregion,
    output logic [UW-1:0]     m_awuser,
    output logic              m_awvalid,
    input  logic              m_awready,
    output logic [DW-1:0]     m_wdata,
    output logic [SW-1:0]     m_wstrb,
    output logic              m_wlast,
    output logic [UW-1:0]     m_wuser,
    output logic              m_wvalid,
    input  logic              m_wready,

    // ---- aggregation sideband (aligned with m_aw*) ------------------------
    output logic              m_aw_agg,   // sub-command is part of a split
    output logic              m_aw_last   // sub-command is the final one
);

    // ---- AW: burst chopper -------------------------------------------------
    // AW into the chopper: gated by the lead-skip FIFO's room when the W
    // framing needs it (g_lead below); otherwise straight through.
    logic w_chop_valid, w_chop_ready;

    mc_axi_burst_chopper #(
        .AXI_ID_WIDTH  (IW),
        .AXI_ADDR_WIDTH(AW),
        .AXI_USER_WIDTH(UW),
        .STRB_BYTES    (SW),
        .AXI_BEATS_PER_BURST   (AXI_BEATS_PER_BURST),
        .PAD_TO_CHUNK  (1)
    ) u_aw_chop (
        .aclk        (aclk),
        .aresetn     (aresetn),
        .fub_axid    (fub_awid),
        .fub_axaddr  (fub_awaddr),
        .fub_axlen   (fub_awlen),
        .fub_axsize  (fub_awsize),
        .fub_axburst (fub_awburst),
        .fub_axlock  (fub_awlock),
        .fub_axcache (fub_awcache),
        .fub_axprot  (fub_awprot),
        .fub_axqos   (fub_awqos),
        .fub_axregion(fub_awregion),
        .fub_axuser  (fub_awuser),
        .fub_axvalid (w_chop_valid),
        .fub_axready (w_chop_ready),
        .m_axid      (m_awid),
        .m_axaddr    (m_awaddr),
        .m_axlen     (m_awlen),
        .m_axsize    (m_awsize),
        .m_axburst   (m_awburst),
        .m_axlock    (m_awlock),
        .m_axcache   (m_awcache),
        .m_axprot    (m_awprot),
        .m_axqos     (m_awqos),
        .m_axregion  (m_awregion),
        .m_axuser    (m_awuser),
        .m_axvalid   (m_awvalid),
        .m_axready   (m_awready),
        .m_ax_agg    (m_aw_agg),
        .m_ax_last   (m_aw_last)
    );

    generate if (AXI_BEATS_PER_BURST == 1) begin : g_plain
    // One AXI beat per DRAM burst: every start is burst-aligned, and the W
    // framing below is the splitter as it was before BUG-010, bit for bit.
    assign w_chop_valid = fub_awvalid;
    assign fub_awready  = w_chop_ready;
        // ---- W: pass data through, regenerate WLAST every AXI_BEATS_PER_BURST beats -----
        // A DRAM burst is indivisible: the device always transfers BL beats. So a
        // host burst that does NOT fill a whole DRAM burst is completed here with
        // zero-strobe FILLER beats rather than rejected. strb=0 becomes DM=1 in
        // mc_dfi_wr_serializer (dfi_wrdata_mask_o = ~wd_strb_i), so the device
        // clocks the beat and writes nothing -- which is exactly what DDR2's data
        // mask is for. That makes EVERY legal AxLEN work, including AxLEN=0.
        //
        // Before this, a short or ragged burst reached mc_wr_intake with
        // (awlen+1)*GEAR != BL and was answered with SLVERR and dropped, so a
        // compliant master issuing a single-beat write silently lost it.
        logic [8:0] r_wcnt;   // beats until the next re-framed WLAST (down-counter)
        logic [8:0] r_pad;    // filler beats still owed on the current chunk
        logic       w_padding;
        logic       w_wacc;
        logic       w_short_last;

        assign w_padding = (r_pad != 9'd0);

        // While padding the host is held off (fub_wready low) and the filler beats
        // are generated locally; data/user are don't-care because strb is zero.
        assign m_wdata    = w_padding ? '0   : fub_wdata;
        assign m_wstrb    = w_padding ? '0   : fub_wstrb;
        assign m_wuser    = w_padding ? '0   : fub_wuser;
        assign m_wvalid   = w_padding ? 1'b1 : fub_wvalid;
        assign fub_wready = w_padding ? 1'b0 : m_wready;

        // WLAST closes a chunk ONLY at the CHUNK boundary now. The host's own
        // wlast no longer terminates a short chunk -- it starts the padding.
        assign m_wlast = w_padding ? (r_pad == 9'd1) : (r_wcnt == 9'd0);

        assign w_wacc = m_wvalid && m_wready;


        // Host ended its burst mid-chunk: owe (r_wcnt) filler beats.
        assign w_short_last = fub_wlast && (r_wcnt != 9'd0);

        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) begin
                r_wcnt <= 9'(AXI_BEATS_PER_BURST - 1);
                r_pad  <= 9'd0;
            end else if (w_wacc) begin
                if (w_padding) begin
                    r_pad  <= r_pad - 9'd1;
                    // last filler closes the chunk and rearms the counter
                    r_wcnt <= (r_pad == 9'd1) ? 9'(AXI_BEATS_PER_BURST - 1)
                                              : (r_wcnt - 9'd1);
                end else if (w_short_last) begin
                    r_pad  <= r_wcnt;
                    r_wcnt <= r_wcnt - 9'd1;
                end else begin
                    r_wcnt <= m_wlast ? 9'(AXI_BEATS_PER_BURST - 1) : (r_wcnt - 9'd1);
                end
            end
        )
    end else begin : g_lead
    // ---- W with a leading pad (memory-controllers BUG-010, 2026-12-18) ----
    // A host burst that starts beat-aligned but mid DRAM burst: the chopper
    // sends its first sub-command at the start address (the intake aligns the
    // column down to the burst) and declares the whole burst, so the W stream
    // must carry `skip` zero-strobe filler beats IN FRONT of the host's first
    // beat, as it carries them behind a short tail. Those masked beats write
    // nothing. W framing is counted, not addressed, so the skip of each host
    // burst is queued in AW order at AW accept (AXI4: no W interleaving) and a
    // host burst's first W beat waits for its own AW's skip. That is the only
    // new wait, and it is on its own AW: W of the burst before never waits.
    localparam int BEAT_BO = $clog2(SW);
    localparam int SKW     = $clog2(AXI_BEATS_PER_BURST);
    logic           w_sk_push, w_sk_room, w_sk_valid, w_sk_pop;
    logic [SKW-1:0] w_sk;
    assign w_chop_valid = fub_awvalid && w_sk_room;
    assign fub_awready  = w_chop_ready && w_sk_room;
    assign w_sk_push    = fub_awvalid && fub_awready;

    gaxi_fifo_sync #(.DATA_WIDTH(SKW), .DEPTH(4)) u_skip_q (
        .axi_aclk   (aclk),
        .axi_aresetn(aresetn),
        .wr_valid   (w_sk_push),
        .wr_ready   (w_sk_room),
        .wr_data    (fub_awaddr[BEAT_BO +: SKW]),
        .rd_ready   (w_sk_pop),
        .count      (),
        .rd_valid   (w_sk_valid),
        .rd_data    (w_sk)
    );

    logic [8:0] r_wcnt;   // beats until the next re-framed WLAST (down-counter)
    logic [8:0] r_pad;    // tail filler beats still owed on the current chunk
    logic [8:0] r_lead;   // lead filler beats still owed (after the first one)
    logic       r_wfirst; // the next host W beat opens a host burst
    logic       w_padding, w_hold, w_lpad, w_wacc, w_short_last;
    logic [8:0] w_lead_now;

    assign w_padding  = (r_pad != 9'd0);
    // a host burst's start waits for its AW's skip (behind any tail padding)
    assign w_hold     = !w_padding && r_wfirst && !w_sk_valid;
    assign w_lead_now = r_wfirst ? 9'(w_sk) : r_lead;
    assign w_lpad     = !w_padding && !w_hold && (w_lead_now != 9'd0);

    assign m_wdata    = (w_padding || w_lpad) ? '0   : fub_wdata;
    assign m_wstrb    = (w_padding || w_lpad) ? '0   : fub_wstrb;
    assign m_wuser    = (w_padding || w_lpad) ? '0   : fub_wuser;
    assign m_wvalid   = w_hold ? 1'b0 : ((w_padding || w_lpad) ? 1'b1 : fub_wvalid);
    assign fub_wready = (w_hold || w_padding || w_lpad) ? 1'b0 : m_wready;

    // a lead pad never closes a chunk: skip < AXI_BEATS_PER_BURST, and at
    // least one host beat follows it in the same chunk
    assign m_wlast = w_padding ? (r_pad == 9'd1) : (r_wcnt == 9'd0);

    assign w_wacc = m_wvalid && m_wready;
    // the skip is consumed by the burst's first beat out, pad or data
    assign w_sk_pop = w_wacc && !w_padding && r_wfirst;

    assign w_short_last = fub_wlast && (r_wcnt != 9'd0);

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_wcnt   <= 9'(AXI_BEATS_PER_BURST - 1);
            r_pad    <= 9'd0;
            r_lead   <= 9'd0;
            r_wfirst <= 1'b1;
        end else if (w_wacc) begin
            if (w_padding) begin
                r_pad  <= r_pad - 9'd1;
                r_wcnt <= (r_pad == 9'd1) ? 9'(AXI_BEATS_PER_BURST - 1)
                                          : (r_wcnt - 9'd1);
            end else if (w_lpad) begin
                r_lead   <= w_lead_now - 9'd1;
                r_wfirst <= 1'b0;
                r_wcnt   <= r_wcnt - 9'd1;
            end else begin
                r_wfirst <= fub_wlast;
                if (w_short_last) begin
                    r_pad  <= r_wcnt;
                    r_wcnt <= r_wcnt - 9'd1;
                end else begin
                    r_wcnt <= m_wlast ? 9'(AXI_BEATS_PER_BURST - 1) : (r_wcnt - 9'd1);
                end
            end
        end
    )
    end endgenerate

endmodule : mc_wr_splitter

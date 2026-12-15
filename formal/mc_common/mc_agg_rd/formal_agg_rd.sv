// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Formal wrapper for mc_agg_rd -- the read side of the aggregation CAM
// (memory-controllers MC-044, common-ip/docs/mc_agg_cam.md section 9.1).
// The properties live in agg_rd_props.svh, spliced into the block's flat
// (they need its internal nets; the RTL carries no assertions).
//
// Environment: a host AR that holds valid and payload until accepted; any
// backlog; AGG.enable / age / idle free constants (age <= 6); downstream
// ready free (F_LIVE: held high). 2 entries, 2-bit id, 2 beats per burst,
// 8-bit address and data.
`timescale 1ns / 1ps
module formal_agg_rd #(
    parameter bit F_LIVE = 1'b0
) (
    input logic aclk
);
    localparam int IW = 2, AW = 8, DW = 8, BEATS = 2;
    (* anyseq *)   logic          f_valid, f_bl, f_rdy;
    (* anyseq *)   logic [IW-1:0] f_id;
    (* anyseq *)   logic [AW-1:0] f_addr;
    (* anyseq *)   logic [7:0]    f_len;
    (* anyseq *)   logic [2:0]    f_size;
    (* anyseq *)   logic [1:0]    f_burst;
    (* anyconst *) logic          c_en;
    (* anyconst *) logic [5:0]    c_age;
    (* anyconst *) logic [3:0]    c_idle;

    logic aresetn = 1'b0;
    always @(posedge aclk) aresetn <= 1'b1;

    logic          s_arready, m_arvalid;
    logic [IW-1:0] m_arid;
    logic [AW-1:0] m_araddr;
    logic [7:0]    m_arlen;
    logic [BEATS-1:0] m_mlast;

    always_comb assume (c_age <= 6);
    always_comb assume (f_len <= 3);
    if (F_LIVE) begin : g_live
        always_comb assume (f_rdy);
    end

    // the host holds a presented AR, unchanged, until it is taken
    logic          p_valid, p_ready;
    logic [IW-1:0] p_id;  logic [AW-1:0] p_addr; logic [7:0] p_len;
    logic [2:0]    p_size; logic [1:0] p_burst;
    always @(posedge aclk) begin
        p_valid <= aresetn && f_valid; p_ready <= s_arready;
        p_id <= f_id; p_addr <= f_addr; p_len <= f_len; p_size <= f_size; p_burst <= f_burst;
    end
    always @(posedge aclk)
        if (aresetn && p_valid && !p_ready)
            assume (f_valid && f_id == p_id && f_addr == p_addr && f_len == p_len
                    && f_size == p_size && f_burst == p_burst);

    mc_agg_rd #(
        .NUM_ENTRIES(2), .AXI_ID_WIDTH(IW), .AXI_ADDR_WIDTH(AW), .AXI_DATA_WIDTH(DW),
        .AXI_USER_WIDTH(1), .AXI_BEATS_PER_BURST(BEATS)
    ) dut (
        .aclk(aclk), .aresetn(aresetn),
        .cfg_enable_i(c_en), .cfg_age_i(c_age), .backlog_i(f_bl), .cfg_idle_i(c_idle),
        .s_axi_arid(f_id), .s_axi_araddr(f_addr), .s_axi_arlen(f_len), .s_axi_arsize(f_size),
        .s_axi_arburst(f_burst), .s_axi_arlock(1'b0), .s_axi_arcache(4'd0), .s_axi_arprot(3'd0),
        .s_axi_arqos(4'd0), .s_axi_arregion(4'd0), .s_axi_aruser(1'b0),
        .s_axi_arvalid(aresetn && f_valid), .s_axi_arready(s_arready),
        .m_axi_arid(m_arid), .m_axi_araddr(m_araddr), .m_axi_arlen(m_arlen), .m_axi_arsize(),
        .m_axi_arburst(), .m_axi_arlock(), .m_axi_arcache(), .m_axi_arprot(), .m_axi_arqos(),
        .m_axi_arregion(), .m_axi_aruser(), .m_axi_arvalid(m_arvalid), .m_axi_arready(f_rdy),
        .m_ar_mlast_o(m_mlast), .dbg_merge_o(), .busy_o()
    );

    // downstream: a presented AR holds, unchanged, until taken
    logic          q_valid, q_ready;
    logic [IW-1:0] q_id; logic [AW-1:0] q_addr; logic [7:0] q_len; logic [BEATS-1:0] q_mlast;
    always @(posedge aclk) begin
        q_valid <= aresetn && m_arvalid; q_ready <= f_rdy;
        q_id <= m_arid; q_addr <= m_araddr; q_len <= m_arlen; q_mlast <= m_mlast;
    end
    always @(posedge aclk)
        if (aresetn && q_valid && !q_ready)
            a_hold: assert (m_arvalid && m_arid == q_id && m_araddr == q_addr
                            && m_arlen == q_len && m_mlast == q_mlast);

    // cover: a two-member read leaves
    always @(posedge aclk)
        if (aresetn) c_two: cover (m_arvalid && f_rdy && (m_mlast == 2'b11));
endmodule

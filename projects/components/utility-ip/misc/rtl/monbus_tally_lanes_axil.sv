// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: monbus_tally_lanes_axil
// Purpose: The MonBus tally with N_LANES packet-stream inputs, each feeding
//          its own monbus_pkt_tally, behind ONE host interface: the count
//          read port, the config write port (profile CAM, watch, latch
//          select; tally_regs.rdl) and the config read port of
//          monbus_tally_axil, unchanged.
//
//          Why lanes: a single tally takes at most one packet a cycle, and
//          the observers that share it can offer more than that between
//          them (the cache-ip reference rig: 1.71 packets a cycle from four
//          MonBus clients, basalt TASK-001). One lane per client gives every
//          client its own packet-a-cycle path; nothing is arbitrated, so no
//          client's rate depends on another's.
//
//          Host view, identical to a single tally:
//            count(bin)  = saturating sum over the lanes of that bin. The
//                          profile is loaded into every lane (config writes
//                          broadcast), and a packet lands in exactly one
//                          lane, so the sum is the count a single tally
//                          would hold.
//            latches     = TALLY_NUM_LATCH slots in all, TALLY_NUM_LATCH /
//                          N_LANES per lane. LATCH_STATUS.FILL is the total;
//                          LATCH_SEL s reads the lanes' filled slots in lane
//                          order (lane 0's first, then lane 1's ...), so a
//                          host that reads slots 0 .. FILL-1 sees every
//                          capture. Captures are not in arrival order across
//                          lanes; each carries its timestamp.
//            freeze / clear apply to every lane at once.
//
//          monbus_tally_axil is this module with one lane, ONE_PER_CYCLE 0,
//          behind its 3-beat AXIL record reassembler.
//
// Parameters:
//   N_LANES         : packet-stream inputs (>= 1)
//   ONE_PER_CYCLE   : each lane's monbus_pkt_tally takes a packet every
//                     cycle (1) or every other cycle (0, the original)
//   TALLY_NUM_LATCH : first-event capture slots in all; a multiple of N_LANES
//   (the rest as monbus_tally_axil)
//
// Subsystem: utility-ip/misc
// Author: sean galloway

`timescale 1ns / 1ps
`include "reset_defs.svh"

module monbus_tally_lanes_axil
    import ocelus_common_pkg::*;
#(
    parameter int ADDR_WIDTH        = 32,
    parameter int DATA_WIDTH        = 64,
    parameter int TALLY_COUNT_WIDTH = 32,
    parameter int TALLY_ADDR_BITS   = 7,
    parameter int TALLY_NUM_LATCH   = 4,
    parameter int N_PROFILE         = 64,
    parameter int N_LANES           = 1,
    parameter bit ONE_PER_CYCLE     = 1'b0,
    parameter int PROF_IDX_W        = (N_PROFILE > 1) ? $clog2(N_PROFILE) : 1,
    parameter int PROF_KEY_W        = 32
) (
    input  logic                                   aclk,
    input  logic                                   aresetn,

    // === packet ingest, one valid/ready stream per lane ===
    input  logic [N_LANES-1:0]                     in_valid,
    output logic [N_LANES-1:0]                     in_ready,
    input  logic [N_LANES-1:0][MONBUS_PKT_WIDTH-1:0] in_packet,
    input  logic [N_LANES-1:0][MONBUS_TS_WIDTH-1:0]  in_ts,

    // === READ port 1: count / bin readback (AR/R only) ===
    input  logic [ADDR_WIDTH-1:0]   cnt_araddr,
    input  logic [2:0]              cnt_arprot,
    input  logic                    cnt_arvalid,
    output logic                    cnt_arready,
    output logic [DATA_WIDTH-1:0]   cnt_rdata,
    output logic [1:0]              cnt_rresp,
    output logic                    cnt_rvalid,
    input  logic                    cnt_rready,

    // === WRITE port 2: config (AW/W/B only) ===
    input  logic [ADDR_WIDTH-1:0]   cfgw_awaddr,
    input  logic [2:0]              cfgw_awprot,
    input  logic                    cfgw_awvalid,
    output logic                    cfgw_awready,
    input  logic [DATA_WIDTH-1:0]   cfgw_wdata,
    input  logic [DATA_WIDTH/8-1:0] cfgw_wstrb,
    input  logic                    cfgw_wvalid,
    output logic                    cfgw_wready,
    output logic [1:0]              cfgw_bresp,
    output logic                    cfgw_bvalid,
    input  logic                    cfgw_bready,

    // === READ port 2: config / status readback (AR/R only) ===
    input  logic [ADDR_WIDTH-1:0]   cfgr_araddr,
    input  logic [2:0]              cfgr_arprot,
    input  logic                    cfgr_arvalid,
    output logic                    cfgr_arready,
    output logic [DATA_WIDTH-1:0]   cfgr_rdata,
    output logic [1:0]              cfgr_rresp,
    output logic                    cfgr_rvalid,
    input  logic                    cfgr_rready,

    input  logic                    tally_freeze,
    input  logic                    tally_flush,      // no-op (no cache); kept for compat
    output logic                    tally_flush_busy, // high while any lane's clear walk runs
    input  logic                    tally_clear
);

    initial begin
        if (N_LANES < 1 || (TALLY_NUM_LATCH % N_LANES) != 0 || TALLY_NUM_LATCH < N_LANES)
            $error("monbus_tally_lanes_axil: TALLY_NUM_LATCH must be a nonzero multiple of N_LANES");
    end

    localparam int LANE_LATCH  = TALLY_NUM_LATCH / N_LANES;
    localparam int LANE_LSEL_W = (LANE_LATCH > 1) ? $clog2(LANE_LATCH) : 1;
    localparam int LANE_FILL_W = $clog2(LANE_LATCH + 1);
    localparam int LFILL_WIDTH = $clog2(TALLY_NUM_LATCH + 1);
    localparam int LANE_W      = (N_LANES > 1) ? $clog2(N_LANES) : 1;

    // ------------------------------------------------------------------------
    // WRITE port 2 -- config: AW and W accepted INDEPENDENTLY (the bridge may
    // present AW then wait for awready before W -- coupling them deadlocks). The
    // write fires once both have landed; the byte offset selects a register
    // (CAM_CLEAR / CAM_KEY / CAM_LOAD -- see the decode below).
    // ------------------------------------------------------------------------
    logic                    r_cfgw_bvalid;
    logic                    r_aw_done, r_w_done;
    logic [ADDR_WIDTH-1:0]   r_cfgw_awaddr;
    logic [DATA_WIDTH-1:0]   r_cfgw_wdata;
    logic                    w_cfgw_wr;
    assign cfgw_awready = ~r_aw_done;                 // accept a new AW when idle
    assign cfgw_wready  = ~r_w_done;                  // accept a new W  when idle
    assign w_cfgw_wr    = r_aw_done & r_w_done & ~r_cfgw_bvalid;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_aw_done <= 1'b0; r_w_done <= 1'b0; r_cfgw_bvalid <= 1'b0;
        end else begin
            if (cfgw_awvalid & cfgw_awready) begin r_cfgw_awaddr <= cfgw_awaddr; r_aw_done <= 1'b1; end
            if (cfgw_wvalid  & cfgw_wready)  begin r_cfgw_wdata  <= cfgw_wdata;  r_w_done  <= 1'b1; end
            if (w_cfgw_wr) begin
                r_aw_done <= 1'b0; r_w_done <= 1'b0; r_cfgw_bvalid <= 1'b1;
            end else if (cfgw_bready & r_cfgw_bvalid) begin
                r_cfgw_bvalid <= 1'b0;
            end
        end
    )
    assign cfgw_bvalid = r_cfgw_bvalid;
    assign cfgw_bresp  = 2'b00;

    // ------------------------------------------------------------------------
    // Control registers -- GENERATED, from tally_regs.rdl.
    //
    // These were five hardcoded localparams (REG_CAM_CLEAR = 12'h100 and four
    // more) with a hand-rolled decode. Nothing that works by name could reach
    // them: the host carried literal offsets, the board register walk covered
    // four endpoints and not this one, and no check tied the RTL decode to what
    // the host believed. The tally binned 11.38M packets on silicon with its own
    // controls as the one block in the design behind no register block.
    //
    // Offsets and reset values are UNCHANGED, so a host built against the old
    // literals still works. The 8-byte spacing stays load bearing: the cfg port
    // is 64 bits, so one 32-bit register per 64-bit word means a 4-byte-strided
    // access can never land on an empty high half.
    //
    // Write path only. Reads are served combinationally from hwif_out below,
    // which avoids arbitrating this single cpuif port between the independent
    // AXI write and read channels.
    // ------------------------------------------------------------------------
    localparam int TALLY_CPUIF_AW = tally_regs_top_pkg::TALLY_REGS_TOP_MIN_ADDR_WIDTH;

    tally_regs_top_pkg::tally_regs_top__out_t w_tally_hwif;

    tally_regs_top u_tally_regs (
        .clk                  (aclk),
        .rst                  (~aresetn),
        .s_cpuif_req          (w_cfgw_wr),
        .s_cpuif_req_is_wr    (1'b1),
        .s_cpuif_addr         (TALLY_CPUIF_AW'(r_cfgw_awaddr)),
        .s_cpuif_wr_data      (r_cfgw_wdata[31:0]),
        .s_cpuif_wr_biten     ({32{1'b1}}),
        .s_cpuif_req_stall_wr (),
        .s_cpuif_req_stall_rd (),
        .s_cpuif_rd_ack       (),
        .s_cpuif_rd_err       (),
        .s_cpuif_rd_data      (),
        .s_cpuif_wr_ack       (),
        .s_cpuif_wr_err       (),
        .hwif_out             (w_tally_hwif)
    );

    // CAM programming. swmod is a write STROBE, not a value test: the host
    // clears by writing ZERO (host_obs_campaign.py), exactly as the old decode
    // fired on any write to 0x100. A bit-must-be-set model would silently stop
    // clearing the CAM.
    logic                    w_profile_clear;
    logic                    w_profile_we;
    logic [PROF_IDX_W-1:0]   w_profile_waddr;
    logic                    w_profile_wvalid;
    logic [PROF_KEY_W-1:0]   w_profile_wkey;
    assign w_profile_clear  = w_tally_hwif.TALLY.CAM_CLEAR.CLEAR.swmod;

    // The load pulse is DELAYED ONE CYCLE, and it has to be. swmod is
    // combinational with the bus write (decoded_reg_strb && is_wr), while
    // INDEX/VALID are field_storage that only take the written value on the
    // NEXT edge -- so at the instant swmod fires they still hold the PREVIOUS
    // CAM_LOAD's index. Loading on the raw swmod writes every entry one slot
    // late: the fub test caught it as bin 0 counting 200 where 250 was
    // expected and bin 1 holding the 250, a whole histogram shifted by one.
    //
    // The hand-rolled decode this replaced took the index straight off wdata in
    // the same cycle as the strobe, so it never had the skew. Delaying the
    // pulse re-aligns the strobe with the storage instead of reaching around
    // the register block for the data.
    logic r_cam_load_pulse;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) r_cam_load_pulse <= 1'b0;
        else                        r_cam_load_pulse <= w_tally_hwif.TALLY.CAM_LOAD.INDEX.swmod;
    )
    assign w_profile_we     = r_cam_load_pulse;
    assign w_profile_waddr  = w_tally_hwif.TALLY.CAM_LOAD.INDEX.value[PROF_IDX_W-1:0];
    assign w_profile_wvalid = w_tally_hwif.TALLY.CAM_LOAD.VALID.value;
    assign w_profile_wkey   = w_tally_hwif.TALLY.CAM_KEY.KEY.value[PROF_KEY_W-1:0];

    // First-event capture control. ARMED BY DEFAULT with an empty pkt_type mask
    // (the reset values live in the RDL): the watch condition is
    // (mask[pkt_type] || out-of-profile), so the default captures exactly the
    // first TALLY_NUM_LATCH UNEXPECTED packets -- which is the whole point of
    // the UNEXPECTED bin. Without it the bin gives a count and no way to see
    // WHICH message was out of profile.
    logic                    w_watch_arm;
    logic [15:0]             w_watch_mask;
    logic [7:0]              w_latch_sel;
    assign w_watch_arm  = w_tally_hwif.TALLY.WATCH_CTRL.ARM.value;
    assign w_watch_mask = w_tally_hwif.TALLY.WATCH_CTRL.MASK.value;
    assign w_latch_sel  = w_tally_hwif.TALLY.LATCH_SEL.SEL.value;

    // ------------------------------------------------------------------------
    // The lanes. Profile and window controls broadcast; each lane counts the
    // packets of its own stream.
    // ------------------------------------------------------------------------
    logic [TALLY_ADDR_BITS-1:0]   r_cnt_rd_addr;
    logic [TALLY_COUNT_WIDTH-1:0] w_lane_count [N_LANES];
    logic [LANE_LSEL_W-1:0]       w_lane_lsel   [N_LANES];
    logic                         w_lane_lvalid [N_LANES];
    logic [MONBUS_PKT_WIDTH-1:0]  w_lane_lpkt   [N_LANES];
    logic [MONBUS_TS_WIDTH-1:0]   w_lane_lts    [N_LANES];
    logic [LANE_FILL_W-1:0]       w_lane_lfill  [N_LANES];
    logic [N_LANES-1:0]           w_lane_busy;

    for (genvar l = 0; l < N_LANES; l++) begin : gen_lane
        monbus_pkt_tally #(
            .PKT_WIDTH(MONBUS_PKT_WIDTH), .TS_WIDTH(MONBUS_TS_WIDTH),
            .COUNT_WIDTH(TALLY_COUNT_WIDTH),
            .NUM_LATCH(LANE_LATCH), .ADDR_BITS(TALLY_ADDR_BITS),
            .N_PROFILE(N_PROFILE), .ONE_PER_CYCLE(ONE_PER_CYCLE)
        ) u_tally (
            .clk(aclk), .rst_n(aresetn),
            .in_valid(in_valid[l]), .in_ready(in_ready[l]),
            .in_packet(in_packet[l]), .in_ts(in_ts[l]),
            .i_freeze(tally_freeze), .i_flush(tally_flush),
            .o_flush_busy(w_lane_busy[l]), .i_clear(tally_clear),
            .rd_addr(r_cnt_rd_addr), .rd_count(w_lane_count[l]),
            .i_watch_arm(w_watch_arm), .i_watch_pkttype_mask(w_watch_mask),
            .latch_sel(w_lane_lsel[l]), .latch_valid(w_lane_lvalid[l]),
            .latch_packet(w_lane_lpkt[l]), .latch_ts(w_lane_lts[l]),
            .latch_fill(w_lane_lfill[l]),
            .profile_clear(w_profile_clear), .profile_we(w_profile_we),
            .profile_waddr(w_profile_waddr), .profile_wvalid(w_profile_wvalid),
            .profile_wkey(w_profile_wkey)
        );
    end
    assign tally_flush_busy = |w_lane_busy;

    // count(bin): the saturating sum of the lanes' counts of the bin
    localparam int SUM_W = TALLY_COUNT_WIDTH + LANE_W + 1;
    logic [TALLY_COUNT_WIDTH-1:0] w_rd_count;
    always_comb begin
        logic [SUM_W-1:0] sum;
        sum = '0;
        for (int l = 0; l < N_LANES; l++)
            sum = sum + SUM_W'(w_lane_count[l]);
        w_rd_count = (sum > SUM_W'({TALLY_COUNT_WIDTH{1'b1}})) ? {TALLY_COUNT_WIDTH{1'b1}}
                                                              : sum[TALLY_COUNT_WIDTH-1:0];
    end

    // The latches as one list: slot s is lane l's slot s - (fill of the lanes
    // before l), for the first lane l whose filled slots reach past s.  The
    // lane and its slot come from the fill counts only; the capture is muxed
    // after (two blocks, so no combinational path runs back into a lane).
    logic [LFILL_WIDTH-1:0]      w_latch_fill;
    logic                        w_latch_valid;
    logic [LANE_W-1:0]           w_latch_lane;
    logic [MONBUS_PKT_WIDTH-1:0] w_latch_packet;
    logic [MONBUS_TS_WIDTH-1:0]  w_latch_ts;
    always_comb begin
        logic [8:0] base;
        base          = '0;
        w_latch_valid = 1'b0;
        w_latch_lane  = '0;
        for (int l = 0; l < N_LANES; l++) begin
            w_lane_lsel[l] = LANE_LSEL_W'({1'b0, w_latch_sel} - base);
            if (!w_latch_valid && ({1'b0, w_latch_sel} < (base + 9'(w_lane_lfill[l])))) begin
                w_latch_valid = 1'b1;
                w_latch_lane  = LANE_W'(l);
            end
            base = base + 9'(w_lane_lfill[l]);
        end
        w_latch_fill = LFILL_WIDTH'(base);
    end
    assign w_latch_packet = w_lane_lpkt[w_latch_lane];
    assign w_latch_ts     = w_lane_lts[w_latch_lane];

    // ------------------------------------------------------------------------
    // READ port 1 — count readback: araddr>>3 selects a bin (8-byte stride: one
    // 32-bit count per 64-bit word -- same reason as the cfg entries above, so a
    // 4-byte-strided read of an odd bin can't fall on an empty high half).
    // ------------------------------------------------------------------------
    logic                         r_cnt_rvalid;

    // rd_count is REGISTERED inside monbus_pkt_tally -- "valid one cycle after
    // rd_addr" (see its port comment). rvalid must therefore lag the address
    // latch by one cycle.
    //
    // It used to assert on the SAME edge that latched r_cnt_rd_addr, so every
    // read returned the PREVIOUS bin's count: a whole histogram shifted by one,
    // with the first read serving stale data. That is not a simulation detail
    // -- the host sweeps these bins over UART through this same port, so board
    // readback was shifted too, and a first-bin read of 0 reads exactly like
    // "the tally counted nothing".
    logic r_cnt_addr_v;                      // address latched, data not yet out
    assign cnt_arready = ~r_cnt_rvalid & ~r_cnt_addr_v;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_cnt_rd_addr <= '0;
            r_cnt_addr_v  <= 1'b0;
            r_cnt_rvalid  <= 1'b0;
        end else begin
            if (cnt_arvalid & cnt_arready)
                r_cnt_rd_addr <= cnt_araddr[TALLY_ADDR_BITS+2:3];
            r_cnt_addr_v <= cnt_arvalid & cnt_arready;
            if (r_cnt_addr_v)                    r_cnt_rvalid <= 1'b1;
            else if (cnt_rvalid & cnt_rready)    r_cnt_rvalid <= 1'b0;
        end
    )
    assign cnt_rvalid = r_cnt_rvalid;
    assign cnt_rresp  = 2'b00;
    assign cnt_rdata  = {{(DATA_WIDTH-TALLY_COUNT_WIDTH){1'b0}}, w_rd_count};

    // ------------------------------------------------------------------------
    // READ port 2 — config/status readback (live; never tied off).
    // 8-byte stride throughout (one 32-bit word per 64-bit bus word), same
    // reason as the count and CAM ports: a 4-byte-strided read of an odd word
    // must not land in an empty high half.
    //   0x00 : identity/version   0x7A11_0001
    //   0x08 : sizing             {N_PROFILE[15:0], TALLY_ADDR_BITS[15:0]}
    //   0x10 : latch status       {valid, fill}  -- how many events captured
    //   0x18 : latch packet[31:0]      0x20 : latch packet[63:32]
    //   0x28 : latch packet[95:64]     0x30 : latch packet[127:96]
    //   0x38 : latch ts[31:0]          0x40 : latch ts[63:32]
    //   else : 0
    // The latch words return the slot selected by LATCH_SEL. Read the status
    // word first: fill is the number of valid slots.
    // ------------------------------------------------------------------------
    localparam logic [31:0] TALLY_ID = 32'h7A11_0000;   // "TA11" tag
    logic [ADDR_WIDTH-1:0] r_cfgr_araddr;
    logic                  r_cfgr_rvalid;
    logic [31:0]           w_cfgr_word;

    assign cfgr_arready = ~r_cfgr_rvalid;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_cfgr_araddr <= '0;
            r_cfgr_rvalid <= 1'b0;
        end else begin
            if (cfgr_arvalid & cfgr_arready) r_cfgr_araddr <= cfgr_araddr;
            if (cfgr_arvalid & cfgr_arready)     r_cfgr_rvalid <= 1'b1;
            else if (cfgr_rvalid & cfgr_rready)  r_cfgr_rvalid <= 1'b0;
        end
    )
    // Register readback lives at 0x100+, the ID/latch window at 0x000-0x047, so
    // araddr[8] separates them and the existing decode is untouched. Before
    // this, [6:3] ignored the high bits and a read of 0x100 aliased onto the ID
    // word -- the registers were unreadable by construction, which is half of
    // why the walk could not cover them.
    //
    // Write-only registers (CAM_CLEAR, CAM_LOAD) read back ZERO, matching their
    // sw=w declaration in the RDL. Returning stored values instead would make
    // the walk fail on registers that are behaving correctly.
    logic [31:0] w_cfgr_reg_word;
    always_comb begin
        unique case (r_cfgr_araddr[8:3])
            6'h20:   w_cfgr_reg_word = 32'h0;                                  // 0x100 CAM_CLEAR  (w)
            6'h21:   w_cfgr_reg_word = w_tally_hwif.TALLY.CAM_KEY.KEY.value;   // 0x108 CAM_KEY
            6'h22:   w_cfgr_reg_word = 32'h0;                                  // 0x110 CAM_LOAD   (w)
            6'h23:   w_cfgr_reg_word = {w_tally_hwif.TALLY.WATCH_CTRL.ARM.value,
                                        15'h0,
                                        w_tally_hwif.TALLY.WATCH_CTRL.MASK.value};
            6'h24:   w_cfgr_reg_word = {24'h0, w_tally_hwif.TALLY.LATCH_SEL.SEL.value};
            default: w_cfgr_reg_word = 32'h0;
        endcase
    end

    always_comb begin
        if (r_cfgr_araddr[8]) w_cfgr_word = w_cfgr_reg_word;
        else
        unique case (r_cfgr_araddr[6:3])
            4'd0:    w_cfgr_word = TALLY_ID | 32'h1;   // bit0 = CAM always on
            4'd1:    w_cfgr_word = {N_PROFILE[15:0], TALLY_ADDR_BITS[15:0]};
            4'd2:    w_cfgr_word = {15'h0, w_latch_valid,
                                    {(16-LFILL_WIDTH){1'b0}}, w_latch_fill};
            4'd3:    w_cfgr_word = w_latch_packet[31:0];
            4'd4:    w_cfgr_word = w_latch_packet[63:32];
            4'd5:    w_cfgr_word = w_latch_packet[95:64];
            4'd6:    w_cfgr_word = w_latch_packet[127:96];
            4'd7:    w_cfgr_word = w_latch_ts[31:0];
            4'd8:    w_cfgr_word = w_latch_ts[63:32];
            default: w_cfgr_word = 32'h0;
        endcase
    end
    assign cfgr_rvalid = r_cfgr_rvalid;
    assign cfgr_rresp  = 2'b00;
    assign cfgr_rdata  = {{(DATA_WIDTH-32){1'b0}}, w_cfgr_word};

    /* verilator lint_off UNUSEDSIGNAL */
    wire w_unused = &{1'b0, cnt_araddr[ADDR_WIDTH-1:TALLY_ADDR_BITS+3], cnt_araddr[2:0], cnt_arprot,
                      cfgw_awprot, cfgw_wstrb, cfgr_arprot};
    /* verilator lint_on UNUSEDSIGNAL */

endmodule : monbus_tally_lanes_axil

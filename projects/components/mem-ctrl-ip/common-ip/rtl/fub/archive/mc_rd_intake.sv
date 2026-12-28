// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_rd_intake
// Purpose: Dumb AXI4 read intake, mirror of mc_wr_intake, plus the read
//          snarf path. One AXI burst == one DFI burst.
//
// Structure:
//   1. axi4_slave_rd    — AXI protocol / skid buffering
//   2. addr_mapper      — AR addr -> {rank,bank,row,col}
//   3. SNARF PROBE at the AR inlet: query the wr CAM with {bank,row,col}.
//        HIT  -> source = snarf (data streamed from the CAM's wr-data SRAM)
//        MISS -> source = DFI   -> emit ar_push to the scheduler / rd CAM
//   4. order FIFO       — {source, id} per admitted read, preserves AR order
//   5. source arbiter   — per order-FIFO head, fill the rd-data FIFO from the
//                         tagged source (snarf stream OR DFI read-return)
//   6. rd-data FIFO     — {data, id, last, resp} -> AXI R channel
//
// A CAM hit forces snarf (DRAM is stale for in-flight writes). In-order R:
// a snarf-ready read still waits behind an earlier DFI read at the head.
//
// Documentation: docs/uarch/PUMICE_AXI4_IFC_UARCH.md
`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_rd_intake #(
    parameter int AXI_ID_WIDTH      = 8,
    parameter int AXI_ADDR_WIDTH    = 32,
    parameter int AXI_DATA_WIDTH    = 64,
    parameter int AXI_USER_WIDTH    = 1,
    // (DRAM_BEAT_WIDTH removed: the ifc passed the AXI data width into it,
    //  so the name was a lie and nothing here used it.)
    parameter int NUM_RANKS         = 1,
    parameter int NUM_BANKS         = 8,
    parameter int ROW_WIDTH         = 14,
    parameter int COL_WIDTH         = 10,
    parameter int BYTE_OFFSET_WIDTH = 3,
    // ANDESITE BG DELTA: bank-group field above bank (DDR4 mapping).
    // HAS_BG=0 (generations 2/3) keeps the pre-extraction slices bit-identical.
    parameter int BG_WIDTH        = 1,
    parameter bit HAS_BG          = 0,
    parameter int AXI_BEATS_PER_BURST                = 4,
    parameter int AR_FIFO_DEPTH     = 4,
    parameter int ORDER_FIFO_DEPTH  = 8,
    parameter int RD_FIFO_DEPTH     = 16,
    parameter int SKID_DEPTH_AR     = 2,
    parameter int SKID_DEPTH_R      = 4,
    // 1 = the snarf probe / staged admit / source arbiter (a storage plane
    //     with a write CAM to forward from). 0 = no snarf: the AR is admitted
    //     straight from the skid head, the snarf ports are tied off, R comes
    //     from the DFI return only. Granite's FIFO store has no snarf.
    parameter bit HAS_SNARF         = 1'b1,
    // 1 = the AR is decoded into a registered stage (r_s_*) before ar_push,
    // as the snarf build does, without the snarf probe. Cuts the address
    // decode (ADDR_MAP CSR + mapper) off the store's read-merge search and
    // the return ring's shadow alloc in the push cycle; one cycle of AR
    // latency. Default follows HAS_SNARF (granite TASK-003, 2026-10-30).
    parameter bit AR_STAGE_REG      = HAS_SNARF,
    // RD_FIFO_DEPTH = 0: no rd-data FIFO; the source beat goes straight to
    // the R skid in axi4_slave_rd (the return ring already holds the data).
    // 1 = the address mapper is inside (one per intake). 0 = the plane owns
    //     one shared mapper: this intake presents map_addr_o / map_req_o and
    //     reads the decode back on map_*_i when map_grant_i is high.
    parameter bit HAS_ADDR_MAP      = 1'b1,
    // 1 = R is framed from the metadata the return ring drains with each beat
    //     (mc_rd_return_ring_id: release in order PER AXI ID, pumice TASK-063
    //     round 5) instead of from the AR-order FIFO, which is not built. The
    //     metadata is this intake's order-FIFO word, handed to the ring at
    //     admission (ar_push_meta_o). Needs HAS_SNARF = 0 (a snarf hit takes
    //     no ticket). 0 = the AR-order FIFO, bit-identical.
    parameter bit RD_PER_ID         = 1'b0,

    // Derived
    parameter int IW  = AXI_ID_WIDTH,
    parameter int AW  = AXI_ADDR_WIDTH,
    parameter int DW  = AXI_DATA_WIDTH,
    parameter int UW  = AXI_USER_WIDTH,
    parameter int RKW = (NUM_RANKS > 1) ? $clog2(NUM_RANKS) : 1,
    parameter int BKW = $clog2(NUM_BANKS)
) (
    input  logic                     aclk,
    input  logic                     aresetn,

    input  logic [4:0]               bank_lsb_i,
    input  logic                     hash_en_i,
    input  logic [7:0]               hash_seed_i,

    //=========================================================================
    // AXI4 read slave (post-split: each burst is exactly one DRAM burst)
    //=========================================================================
    input  logic [IW-1:0]            s_axi_arid,
    input  logic [AW-1:0]            s_axi_araddr,
    input  logic [7:0]               s_axi_arlen,
    input  logic [2:0]               s_axi_arsize,
    input  logic [1:0]               s_axi_arburst,
    input  logic                     s_axi_arlock,
    input  logic [3:0]               s_axi_arcache,
    input  logic [2:0]               s_axi_arprot,
    input  logic [3:0]               s_axi_arqos,
    input  logic [3:0]               s_axi_arregion,
    input  logic [UW-1:0]            s_axi_aruser,
    input  logic                     s_axi_arvalid,
    output logic                     s_axi_arready,
    // aggregation sideband (aligned with s_axi_ar, from the splitter): agg=1
    // when the host read splits into >1 sub-command, last=1 on the final sub.
    // Used to collapse per-sub RLAST. Default (agg=0) => pass RLAST per sub.
    input  logic                     ar_agg_i,
    input  logic                     ar_last_i,

    output logic [IW-1:0]            s_axi_rid,
    output logic [DW-1:0]            s_axi_rdata,
    output logic [1:0]               s_axi_rresp,
    output logic                     s_axi_rlast,
    output logic [UW-1:0]            s_axi_ruser,
    output logic                     s_axi_rvalid,
    input  logic                     s_axi_rready,

    //=========================================================================
    // MISS path: read-command push to the scheduler / rd CAM
    //=========================================================================
    output logic                     ar_push_valid_o,
    input  logic                     ar_push_ready_i,
    output logic [RKW-1:0]           ar_push_rank_o,
    output logic [BKW-1:0]           ar_push_bank_o,
    output logic [ROW_WIDTH-1:0]     ar_push_row_o,
    output logic [COL_WIDTH-1:0]     ar_push_col_o,
    output logic [IW-1:0]            ar_push_id_o,
    output logic [3:0]               ar_push_qos_o,   // AxQOS -> CAM (QOS_EN pick)

    //=========================================================================
    // Snarf probe at the AR inlet (to the wr CAM). Combinational hit.
    //=========================================================================
    output logic                     snarf_probe_valid_o,
    output logic [RKW-1:0]           snarf_probe_rank_o,
    output logic [BKW-1:0]           snarf_probe_bank_o,
    output logic [ROW_WIDTH-1:0]     snarf_probe_row_o,
    output logic [COL_WIDTH-1:0]     snarf_probe_col_o,
    output logic [IW-1:0]            snarf_probe_id_o,     // read AXI id
    output logic [7:0]               snarf_probe_len_o,    // read AXI arlen
    input  logic                     snarf_hit_i,
    output logic                     snarf_accept_o,   // AR admitted AND hit

    //=========================================================================
    // Snarf data stream (captured burst from the CAM, in snarf-admit order)
    //=========================================================================
    input  logic                     snarf_rd_valid_i,
    output logic                     snarf_rd_ready_o,
    input  logic [DW-1:0]            snarf_rd_data_i,
    input  logic                     snarf_rd_last_i,

    //=========================================================================
    // DFI read-return stream (for MISS reads, in ar_push order)
    //=========================================================================
    input  logic                     dfi_rd_valid_i,
    output logic                     dfi_rd_ready_o,
    input  logic [DW-1:0]            dfi_rd_data_i,
    input  logic                     dfi_rd_last_i,
    input  logic [1:0]               dfi_rd_resp_i,
    // RD_PER_ID: the order-FIFO word {agg, last, src, len, id} of the read
    // being drained, and of the read being admitted (to the ring)
    input  logic [3+16+AXI_ID_WIDTH-1:0] dfi_rd_meta_i,   // {agg, last, src, skip, len, id}
    output logic [3+16+AXI_ID_WIDTH-1:0] ar_push_meta_o,

    output logic                     busy_o,

    //=========================================================================
    // Shared address mapper (HAS_ADDR_MAP = 0): request / grant / decode
    //=========================================================================
    output logic                     map_req_o,
    output logic [AW-1:0]            map_addr_o,
    input  logic                     map_grant_i,
    input  logic [RKW-1:0]           map_rank_i,
    input  logic [BKW-1:0]           map_bank_i,
    input  logic [ROW_WIDTH-1:0]     map_row_i,
    input  logic [COL_WIDTH-1:0]     map_col_i
);

    import mc_common_pkg::*;

    localparam logic SRC_DFI   = 1'b0;
    localparam logic SRC_SNARF = 1'b1;

    // ---- post-skid AXI (from axi4_slave_rd) --------------------------------
    logic [IW-1:0] fub_arid;    logic [AW-1:0] fub_araddr;  logic [7:0] fub_arlen;
    logic [2:0]    fub_arsize;  logic [1:0]    fub_arburst; logic       fub_arlock;
    logic [3:0]    fub_arcache; logic [2:0]    fub_arprot;  logic [3:0] fub_arqos;
    logic [3:0]    fub_arregion;logic [UW-1:0] fub_aruser;
    logic          fub_arvalid; logic          fub_arready;

    logic [IW-1:0] fub_rid;     logic [DW-1:0] fub_rdata;   logic [1:0] fub_rresp;
    logic          fub_rlast;   logic [UW-1:0] fub_ruser;   logic       fub_rvalid;
    logic          fub_rready;
    logic          w_slave_busy;

    axi4_slave_rd #(
        .SKID_DEPTH_AR (SKID_DEPTH_AR),
        .SKID_DEPTH_R  (SKID_DEPTH_R),
        .AXI_ID_WIDTH  (IW),
        .AXI_ADDR_WIDTH(AW),
        .AXI_DATA_WIDTH(DW),
        .AXI_USER_WIDTH(UW)
    ) u_slave_rd (
        .aclk            (aclk),
        .aresetn         (aresetn),
        .s_axi_arid      (s_axi_arid),
        .s_axi_araddr    (s_axi_araddr),
        .s_axi_arlen     (s_axi_arlen),
        .s_axi_arsize    (s_axi_arsize),
        .s_axi_arburst   (s_axi_arburst),
        .s_axi_arlock    (s_axi_arlock),
        .s_axi_arcache   (s_axi_arcache),
        .s_axi_arprot    (s_axi_arprot),
        .s_axi_arqos     (s_axi_arqos),
        .s_axi_arregion  (s_axi_arregion),
        .s_axi_aruser    (s_axi_aruser),
        .s_axi_arvalid   (s_axi_arvalid),
        .s_axi_arready   (s_axi_arready),
        .s_axi_rid       (s_axi_rid),
        .s_axi_rdata     (s_axi_rdata),
        .s_axi_rresp     (s_axi_rresp),
        .s_axi_rlast     (s_axi_rlast),
        .s_axi_ruser     (s_axi_ruser),
        .s_axi_rvalid    (s_axi_rvalid),
        .s_axi_rready    (s_axi_rready),
        .fub_axi_arid    (fub_arid),
        .fub_axi_araddr  (fub_araddr),
        .fub_axi_arlen   (fub_arlen),
        .fub_axi_arsize  (fub_arsize),
        .fub_axi_arburst (fub_arburst),
        .fub_axi_arlock  (fub_arlock),
        .fub_axi_arcache (fub_arcache),
        .fub_axi_arprot  (fub_arprot),
        .fub_axi_arqos   (fub_arqos),
        .fub_axi_arregion(fub_arregion),
        .fub_axi_aruser  (fub_aruser),
        .fub_axi_arvalid (fub_arvalid),
        .fub_axi_arready (fub_arready),
        .fub_axi_rid     (fub_rid),
        .fub_axi_rdata   (fub_rdata),
        .fub_axi_rresp   (fub_rresp),
        .fub_axi_rlast   (fub_rlast),
        .fub_axi_ruser   (fub_ruser),
        .fub_axi_rvalid  (fub_rvalid),
        .fub_axi_rready  (fub_rready),
        .busy            (w_slave_busy)
    );

    // ---- decode the AR at the inlet ----------------------------------------
    logic [RKW-1:0]       w_rank;
    logic [BKW-1:0]       w_bank;
    logic [ROW_WIDTH-1:0] w_row;
    logic [COL_WIDTH-1:0] w_col;

    // Align the mapped address DOWN to the AXI BEAT. addr_mapper indexes at
    // DEVICE-word granularity (BYTE_OFFSET_WIDTH = log2(DRAM_DEVICE_WIDTH/8)),
    // which is FINER than one AXI beat whenever a beat spans several device
    // words -- e.g. a 128-bit beat over a 64-bit device word. The byte lanes
    // inside a beat are already carried by WSTRB, so an unaligned start
    // address must NOT also shift the column: doing both counts the offset
    // twice and the write lands a beat further on, leaving the requested
    // address untouched. AXI4 requires exactly this: an unaligned first beat
    // keeps the aligned address and narrows the strobes.
    //
    // Aligned traffic is bit-identical (the low bits are already zero). The
    // 64->128 dwidth converter is what produces unaligned beats here, by
    // turning one narrow host beat into a wide beat in its lane.
    //
    // And DOWN to the DRAM BURST (memory-controllers BUG-010, 2026-12-18):
    // the chopper presents a host burst's first sub-command at the host's
    // start, which may sit mid DRAM burst. The column is the burst base, and
    // the beats in front of the start (w_skip, carried in the order word) are
    // drained from the burst and dropped, as the beats past the request are.
    // Before, the column kept the offset and one burst straddled two.
    // Burst-aligned starts are bit-identical (w_skip = 0).
    localparam int BEAT_BO = $clog2(DW / 8);
    localparam int BUBO    = BEAT_BO + $clog2(AXI_BEATS_PER_BURST);
    logic map_req_o_int;   // declared ahead of the mapper block that reads it
    logic [AW-1:0] w_map_addr_rd;
    logic [7:0]    w_skip;            // AXI beats of the DRAM burst before the start
    assign w_map_addr_rd = {fub_araddr[AW-1:BUBO], {BUBO{1'b0}}};
    generate if (AXI_BEATS_PER_BURST > 1) begin : g_skip
        assign w_skip = 8'(fub_araddr[BUBO-1:BEAT_BO]);
    end else begin : g_no_skip
        assign w_skip = 8'd0;
    end endgenerate

    logic w_map_ok;   // the decode of the skid head is valid this cycle
    assign map_addr_o = w_map_addr_rd;
    generate if (HAS_ADDR_MAP) begin : g_map
        mc_addr_mapper #(
            .AXI_ADDR_WIDTH   (AW),
            .NUM_RANKS        (NUM_RANKS),
            .NUM_BANKS        (NUM_BANKS),
            .ROW_WIDTH        (ROW_WIDTH),
            .COL_WIDTH        (COL_WIDTH),
            .BYTE_OFFSET_WIDTH(BYTE_OFFSET_WIDTH),
            .BG_WIDTH        (BG_WIDTH),
            .HAS_BG          (HAS_BG)
        ) u_addr_mapper (
            .axi_addr_i (w_map_addr_rd),
            .bank_lsb_i (bank_lsb_i),
            .hash_en_i  (hash_en_i),
            .hash_seed_i(hash_seed_i),
            .rank_o     (w_rank),
            .bg_o       (),
            .bank_o     (w_bank),
            .row_o      (w_row),
            .col_o      (w_col)
        );
        // ONE driver per branch. This branch once carried `map_req_o = 1'b0`
        // beside a common `map_req_o = map_req_o_int` below: two continuous
        // assigns on one net. Verilator lints that silently; Vivado reports
        // Synth 8-6859 and resolved it by tying the net -- which it had
        // merged with the AR skid's valid -- to GND, so the intake never saw
        // an AR and no read ever issued on the Nexys A7 (pumice BUG-031).
        assign w_map_ok  = 1'b1;
        assign map_req_o = 1'b0;
        wire _unused_map = &{1'b0, map_grant_i, map_rank_i, map_bank_i, map_row_i, map_col_i,
                             map_req_o_int};
    end else begin : g_shared_map
        assign w_rank = map_rank_i;
        assign w_bank = map_bank_i;
        assign w_row  = map_row_i;
        assign w_col  = map_col_i;
        assign w_map_ok  = map_grant_i;
        assign map_req_o = map_req_o_int;
        wire _unused_map = &{1'b0, bank_lsb_i, hash_en_i, hash_seed_i};
    end endgenerate

    // ---- AR admit stage ----------------------------------------------------
    // The snarf probe is REGISTERED inside the wr CAM (it pipelines the
    // rd_intake -> wr_cam cross-module route, historically the worst path at
    // 75 MHz), so a probe presented on cycle c only yields its hit on c+1. The
    // AR being ADMITTED must therefore sit one cycle behind the AR being
    // PROBED. There are two ways to arrange that, and they differ by 2x in
    // throughput.
    //
    // This used to be one `r_armed` bit on the skid head: probe the head, wait
    // a cycle, admit it. Because the arm was cleared by its own admit and
    // could only be re-set the cycle after, admits were capped at one every
    // TWO cycles. One admitted sub-command is exactly one DRAM burst, so that
    // is a hard halving of the read command rate. At a geometry where a burst
    // spans several AXI beats it is invisible -- which is why this suite never
    // saw it -- but the board runs BL4 on x16 with a 32-bit beat, where one
    // burst is ONE beat, and there the gate IS the bandwidth: reads measured
    // 291.7 MB/s against 570 for writes, 97% of the 300 MB/s such a gate
    // allows, while LiteDRAM on the same board and PHY read 579. pumice BUG-011 (was PUMICE-025).
    //
    // Instead, stage the AR: the skid head is the AR being probed, the stage
    // holds the AR being admitted, and the two advance together, so a
    // sub-command is admitted every cycle.
    //
    // While the stage is HELD (downstream not ready) the probe is re-pointed
    // at the stage rather than the head, so its hit is refreshed every cycle.
    // The compare that admits an AR is thus never more than one cycle old --
    // the same exposure the arm bit had. A latched hit would have been cheaper
    // and wrong: it goes stale against writes entering the wr CAM behind it,
    // which is the RAW-forwarding case this probe exists to catch.
    logic                 r_s_valid;
    logic [RKW-1:0]       r_s_rank;
    logic [BKW-1:0]       r_s_bank;
    logic [ROW_WIDTH-1:0] r_s_row;
    logic [COL_WIDTH-1:0] r_s_col;
    logic [IW-1:0]        r_s_id;
    logic [7:0]           r_s_len;
    logic [7:0]           r_s_skip;
    logic [3:0]           r_s_qos;

    logic w_hit, w_can_admit, w_admit, w_s_load;
    logic fub_arready_nomap, map_req_stage_ok;

    // Order-FIFO handshake, declared here because the admit condition below
    // depends on it (the FIFO itself is instantiated further down).
    // ORD_W = {orig_agg, orig_last, source} + skip + AxLEN + id.
    localparam int ORD_W = 3 + 16 + IW;
    logic             w_ord_wr_valid, w_ord_wr_ready;
    logic [ORD_W-1:0] w_ord_wr_data;
    logic             w_ord_rd_valid, w_ord_rd_ready;
    logic [ORD_W-1:0] w_ord_rd_data;

    // Request the shared mapper whenever an AR is at the head and the stage
    // could take it. No READY term in here: ar_push_ready depends on the
    // mapped bank, so a request that waited on it would close a loop through
    // the mapper's address mux (Verilator UNOPTFLAT). A request the intake
    // cannot use this cycle costs the other side one mapper cycle, and the
    // plane alternates the grant when both ask.
    assign map_req_o_int = fub_arvalid && map_req_stage_ok;

    generate if (HAS_SNARF || AR_STAGE_REG) begin : g_snarf
    // w_hit belongs to whatever was probed last cycle, which is by
    // construction the AR now in the stage. Without snarf (AR_STAGE_REG
    // only) nothing hits: the stage is a plain register.
    assign w_hit = HAS_SNARF ? snarf_hit_i : 1'b0;

    assign w_can_admit = w_ord_wr_ready && (w_hit ? 1'b1 : ar_push_ready_i);
    assign w_admit     = r_s_valid && w_can_admit;

    // The head advances exactly when the stage frees (and, with a shared
    // mapper, only when this intake holds it this cycle). w_admit reads only
    // registered stage fields, so it may feed the mapper request.
    assign fub_arready_nomap = !r_s_valid || w_admit;
    assign map_req_stage_ok  = fub_arready_nomap;
    assign fub_arready = fub_arready_nomap && w_map_ok;
    assign w_s_load    = fub_arvalid && fub_arready;

    // Probe whatever will occupy the stage NEXT cycle: the head when the stage
    // is (re)loading, the stage itself when it is held.
    assign snarf_probe_valid_o = w_s_load ? 1'b1      : r_s_valid;
    assign snarf_probe_rank_o  = w_s_load ? w_rank    : r_s_rank;
    assign snarf_probe_bank_o  = w_s_load ? w_bank    : r_s_bank;
    assign snarf_probe_row_o   = w_s_load ? w_row     : r_s_row;
    assign snarf_probe_col_o   = w_s_load ? w_col     : r_s_col;
    assign snarf_probe_id_o    = w_s_load ? fub_arid  : r_s_id;
    assign snarf_probe_len_o   = w_s_load ? fub_arlen : r_s_len;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_s_valid <= 1'b0;
            r_s_rank  <= '0;
            r_s_bank  <= '0;
            r_s_row   <= '0;
            r_s_col   <= '0;
            r_s_id    <= '0;
            r_s_len   <= '0;
            r_s_skip  <= '0;
            r_s_qos   <= '0;
        end else if (w_s_load) begin
            // load wins over admit: admitting and reloading in the same cycle
            // is the steady state, not a conflict
            r_s_valid <= 1'b1;
            r_s_rank  <= w_rank;
            r_s_bank  <= w_bank;
            r_s_row   <= w_row;
            r_s_col   <= w_col;
            r_s_id    <= fub_arid;
            r_s_len   <= fub_arlen;
            r_s_skip  <= w_skip;
            r_s_qos   <= fub_arqos;
        end else if (w_admit) begin
            r_s_valid <= 1'b0;
        end
    )
    end else begin : g_no_snarf
    // No probe to pipeline: the skid head IS the AR being admitted. Every
    // field the order FIFO and ar_push read comes straight off the head.
    assign w_hit        = 1'b0;
    assign w_can_admit  = w_ord_wr_ready && ar_push_ready_i;
    assign r_s_valid    = fub_arvalid && w_map_ok;
    assign w_admit      = r_s_valid && w_can_admit;
    assign fub_arready_nomap = w_can_admit;
    assign fub_arready  = w_admit;
    assign w_s_load     = 1'b0;
    assign map_req_stage_ok = 1'b1;   // the head is the stage; ready is not in the request
    assign r_s_rank = w_rank;  assign r_s_bank = w_bank;  assign r_s_row = w_row;
    assign r_s_col  = w_col;   assign r_s_id   = fub_arid; assign r_s_len = fub_arlen;
    assign r_s_skip = w_skip;
    assign r_s_qos  = fub_arqos;
    assign snarf_probe_valid_o = 1'b0;
    assign snarf_probe_rank_o  = '0;
    assign snarf_probe_bank_o  = '0;
    assign snarf_probe_row_o   = '0;
    assign snarf_probe_col_o   = '0;
    assign snarf_probe_id_o    = '0;
    assign snarf_probe_len_o   = '0;
    wire _unused_snarf = &{1'b0, snarf_hit_i, snarf_rd_valid_i, snarf_rd_data_i, snarf_rd_last_i, w_s_load, fub_arready_nomap};
    end endgenerate

    // ---- aggregation sideband skid-alignment FIFO --------------------------
    // ar_last_i arrives with s_axi_ar (pre-skid). axi4_slave_rd buffers AR in
    // order (registered skid, >=1 cycle), so capture the sideband on s_axi_ar
    // acceptance and replay it on fub_ar admission (1:1, in order), where it
    // rides into the AR-order FIFO to collapse per-sub RLAST.
    logic       w_side_wr_valid, w_side_rd_ready;
    logic [1:0] w_side_data;
    logic       w_side_agg, w_side_last;

    assign w_side_wr_valid = s_axi_arvalid && s_axi_arready;

    gaxi_fifo_sync #(.DATA_WIDTH(2), .DEPTH(SKID_DEPTH_AR + AR_FIFO_DEPTH)) u_ar_side_fifo (
        .axi_aclk   (aclk),
        .axi_aresetn(aresetn),
        .wr_valid   (w_side_wr_valid),
        .wr_data    ({ar_agg_i, ar_last_i}),
        .rd_ready   (w_side_rd_ready),
        .rd_valid   (),
        .rd_data    (w_side_data),
        /* verilator lint_off PINCONNECTEMPTY */
        .wr_ready(),
        .count   ()
        /* verilator lint_on PINCONNECTEMPTY */
    );
    assign {w_side_agg, w_side_last} = w_side_data;

    // ---- order FIFO : {orig_agg, orig_last, source, len, id} ---------------
    // `len` is the sub-command's AxLEN. A DRAM burst always returns AXI_BEATS_PER_BURST beats,
    // but the host may have asked for FEWER (any legal AxLEN, down to a single
    // beat). The beats past the request are drained from the CAM and DROPPED
    // here rather than pushed at the host -- without this a 1-beat read got AXI_BEATS_PER_BURST
    // R beats and the read never framed correctly.

    // Admit is driven from the stage above (w_admit / w_can_admit / fub_arready).
    assign w_ord_wr_valid = w_admit;
    // pop the sideband in lockstep with the order-FIFO write (fub_ar admit)
    assign w_side_rd_ready = w_ord_wr_valid;
    assign w_ord_wr_data  = {w_side_agg, w_side_last, w_hit /*SRC_SNARF=1*/,
                             r_s_skip, r_s_len, r_s_id};

    // snarf accept = this AR was admitted as a snarf hit
    assign snarf_accept_o = w_admit && w_hit;

    // MISS -> ar_push (fires with admission)
    assign ar_push_valid_o = r_s_valid && !w_hit && w_ord_wr_ready;
    assign ar_push_rank_o  = r_s_rank;
    assign ar_push_bank_o  = r_s_bank;
    assign ar_push_row_o   = r_s_row;
    assign ar_push_col_o   = r_s_col;
    assign ar_push_id_o    = r_s_id;
    assign ar_push_qos_o   = r_s_qos;

    assign ar_push_meta_o = w_ord_wr_data;
    // The AR-order FIFO stays at module scope (its hierarchy and state are the
    // default build's, bit for bit); under RD_PER_ID it is never written and
    // never read, and synthesis trims it.
    logic             w_of_wr_ready, w_of_rd_valid;
    logic [ORD_W-1:0] w_of_rd_data;
    gaxi_fifo_sync #(.DATA_WIDTH(ORD_W), .DEPTH(ORDER_FIFO_DEPTH)) u_order_fifo (
        .axi_aclk   (aclk),
        .axi_aresetn(aresetn),
        .wr_valid   (w_ord_wr_valid && !RD_PER_ID),
        .wr_ready   (w_of_wr_ready),
        .wr_data    (w_ord_wr_data),
        .rd_ready   (w_ord_rd_ready && !RD_PER_ID),
        .count      (),
        .rd_valid   (w_of_rd_valid),
        .rd_data    (w_of_rd_data)
    );
    generate if (RD_PER_ID) begin : g_per_id
        if (HAS_SNARF) begin : g_bad
            $error("mc_rd_intake: RD_PER_ID needs HAS_SNARF = 0 (a snarf hit takes no ring ticket)");
        end
        // the ring bounds the reads in flight; R framing comes with each beat
        assign w_ord_wr_ready = 1'b1;
        assign w_ord_rd_valid = dfi_rd_valid_i;
        assign w_ord_rd_data  = dfi_rd_meta_i;
        wire _unused_ord = &{1'b0, w_of_wr_ready, w_of_rd_valid, w_of_rd_data};
    end else begin : g_ord_fifo
        assign w_ord_wr_ready = w_of_wr_ready;
        assign w_ord_rd_valid = w_of_rd_valid;
        assign w_ord_rd_data  = w_of_rd_data;
        wire _unused_meta = &{1'b0, dfi_rd_meta_i};
    end endgenerate

    logic          w_head_agg, w_head_last, w_head_src;
    logic [IW-1:0] w_head_id;
    logic [7:0]    w_head_len, w_head_skip;
    assign {w_head_agg, w_head_last, w_head_src,
            w_head_skip, w_head_len, w_head_id} = w_ord_rd_data;

    // ---- source arbiter : select snarf/DFI by the order-FIFO head ----------
    logic          w_src_valid, w_src_last;
    logic [DW-1:0] w_src_data;
    logic [1:0]    w_src_resp;

    always_comb begin
        if (HAS_SNARF && (w_head_src == SRC_SNARF)) begin
            w_src_valid = snarf_rd_valid_i;
            w_src_data  = snarf_rd_data_i;
            w_src_last  = snarf_rd_last_i;
            w_src_resp  = 2'b00; // OKAY
        end else begin
            w_src_valid = dfi_rd_valid_i;
            w_src_data  = dfi_rd_data_i;
            w_src_last  = dfi_rd_last_i;
            w_src_resp  = dfi_rd_resp_i;
        end
    end

    // ---- rd-data FIFO : {resp, last, id, data} -----------------------------
    localparam int RD_W = 2 + 1 + IW + DW;

    logic            w_rd_wr_valid, w_rd_wr_ready;
    logic [RD_W-1:0] w_rd_wr_data;
    logic            w_rd_rd_valid, w_rd_rd_ready;
    logic [RD_W-1:0] w_rd_rd_data;

    // A source beat is consumed when the head is valid, the source has a beat,
    // and the rd-data FIFO has room.
    // Beats the host actually asked for are FORWARDED; the remainder of the
    // DRAM burst is consumed from the source and dropped. A dropped beat needs
    // no room in the rd-data FIFO, so it must not wait on w_rd_wr_ready.
    logic       w_fwd_beat, w_sub_last;
    logic [7:0] r_fwd;                 // beats forwarded so far, this sub
    // The requested beats are [skip, skip + len] of the DRAM burst (skip is
    // non-zero only on a host burst's first sub-command, BUG-010).
    logic [8:0] w_fwd_end;
    assign w_fwd_end  = 9'(w_head_skip) + 9'(w_head_len);
    assign w_fwd_beat = (r_fwd >= w_head_skip) && (9'(r_fwd) <= w_fwd_end);
    assign w_sub_last = (9'(r_fwd) == w_fwd_end);

    logic w_beat_fire;
    assign w_beat_fire   = w_ord_rd_valid && w_src_valid
                           && (!w_fwd_beat || w_rd_wr_ready);

    assign w_rd_wr_valid = w_ord_rd_valid && w_src_valid && w_fwd_beat;
    // Collapse per-sub RLAST: for a split (agg=1) the host sees RLAST only on
    // the final beat of the final sub (w_head_last); a non-split read (agg=0)
    // passes RLAST per sub unchanged. The order FIFO still pops per sub (on
    // w_src_last) to advance through the burst's sub-commands.
    // RLAST rides the last REQUESTED beat, not the last beat the DRAM burst
    // happened to return (w_src_last), which may be several beats later.
    assign w_rd_wr_data  = {w_src_resp,
                            w_sub_last && (!w_head_agg || w_head_last),
                            w_head_id, w_src_data};

    // Ready back to whichever source the head selects.
    assign snarf_rd_ready_o = HAS_SNARF && w_ord_rd_valid && (w_head_src == SRC_SNARF)
                              && (!w_fwd_beat || w_rd_wr_ready);
    assign dfi_rd_ready_o   = w_ord_rd_valid && (!HAS_SNARF || (w_head_src == SRC_DFI))
                              && (!w_fwd_beat || w_rd_wr_ready);

    // Pop the order FIFO when the last beat of the burst is accepted.
    assign w_ord_rd_ready = w_beat_fire && w_src_last;

    // Forward counter: advances per consumed beat, rearms when the DRAM burst
    // ends (which is also when the order FIFO pops to the next sub-command).
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn))  r_fwd <= 8'd0;
        else if (w_beat_fire)        r_fwd <= w_src_last ? 8'd0 : (r_fwd + 8'd1);
    )

    generate if (RD_FIFO_DEPTH > 0) begin : g_rd_fifo
        gaxi_fifo_sync #(.DATA_WIDTH(RD_W), .DEPTH(RD_FIFO_DEPTH)) u_rd_data_fifo (
            .axi_aclk   (aclk),
            .axi_aresetn(aresetn),
            .wr_valid   (w_rd_wr_valid),
            .wr_ready   (w_rd_wr_ready),
            .wr_data    (w_rd_wr_data),
            .rd_ready   (w_rd_rd_ready),
            .count      (),
            .rd_valid   (w_rd_rd_valid),
            .rd_data    (w_rd_rd_data)
        );
    end else begin : g_no_rd_fifo
        // straight through: the return ring (or snarf stream) is the buffer
        assign w_rd_rd_valid = w_rd_wr_valid;
        assign w_rd_rd_data  = w_rd_wr_data;
        assign w_rd_wr_ready = w_rd_rd_ready;
    end endgenerate

    assign {fub_rresp, fub_rlast, fub_rid, fub_rdata} = w_rd_rd_data;
    assign fub_ruser  = '0;
    assign fub_rvalid = w_rd_rd_valid;
    assign w_rd_rd_ready = fub_rready;

    assign busy_o = w_ord_rd_valid || w_rd_rd_valid || w_slave_busy;

endmodule : mc_rd_intake

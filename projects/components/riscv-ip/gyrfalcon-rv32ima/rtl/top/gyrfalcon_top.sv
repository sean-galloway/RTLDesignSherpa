// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: gyrfalcon_top
// Purpose: The cached gyrfalcon (PRD §4.5, G15, G16; TASK-001 stage 5):
//          gyrfalcon_core at CACHE_EN = 1 with rv32_icache (FETCH_W = 2,
//          PC_FREE = 1), amber as the D$, the CLINT, the uncached port and
//          rv32_axi4_arb onto one AXI4 master: peregrine_top's interface
//          and address map, so the system glue serves both cores.  The
//          cacheless build is gyrfalcon_core itself at CACHE_EN = 0.
//
//          Address map (peregrine P7):
//            0x0200_0000 - 0x0200_FFFF  CLINT (msip, mtimecmp, mtime)
//            (addr & UC_MASK) == UC_BASE  uncached I/O (default
//                                       0x1000_0000 - 0x1FFF_FFFF)
//            everything else            RAM, cacheable (amber)
//          The CLINT decode wins over the window.
//
//          Stalls are per port (the stage-5 review decision): the core is
//          never held (mem_wait is tied low).
//          - Fetch: the I$'s stall stops the fetch buffer filling; the rest
//            of the machine runs on what is in flight.  The core's PC moves
//            on a redirect while the I$ stalls, which is what PC_FREE = 1
//            serves (the I$ reads at the core's next PC every cycle).
//          - D side: the LSU presents one request at a time and keeps it
//            presented until it is accepted; one access is in flight
//            (r_outstanding, until its response).  This wrapper decodes the
//            target, routes the valid / ready and the response, and places
//            the 32-bit word on amber's 64-bit beat (no width converter:
//            be = wstrb << 4*lane, wdata replicated, the response lane
//            registered at the accept).  A response reaches the core only
//            while r_outstanding, so amber's answer to a clean never does.
//
//          D$ clean (amber TASK-004, MAINT_EN = 1): one engine issues
//          amber's clean-all when nothing is in flight and waits for its
//          response.  Sources: fence.i, and the dc_clean_req TB hook (the
//          arch-test signature is read from memory).  While either is
//          pending the core's requests are not accepted.
//
//          fence.i (peregrine P10): the core raises fencei_req with fence.i
//          at the ROB head, every committed store drained and answered.
//          This wrapper cleans the D$, then invalidates the I$, then holds
//          fencei_done until the request drops (the core commits fence.i
//          and restarts fetch at pc + 4).
//
//          Bus errors (peregrine TASK-005):
//          - I$ refill error: the fetch is presented with imem_fault (the
//            core's instruction access fault, precise);
//          - load: the error rides on the response to the LSU (the load
//            completes with a load access fault, precise at the head);
//          - store: a store drains after it commits, so its error cannot be
//            precise (the stage-5 review decision, option a).  It is
//            recorded here like amber's failed write-back: a sticky error
//            (address, overflow) that is platform interrupt 16 and the
//            core's mbuserr, merged with amber's (amber's address wins when
//            both are set; either one after the other sets overflow), and
//            cleared by a write to mbuserr.
//
// Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
// Subsystem: riscv-ip/gyrfalcon-rv32ima
//
// Author: sean galloway
// Created: 2026-11-30
//
// Parameters:
//   - RESET_ADDR and the out-of-order sizes, RECOVERY_MODE, RESTORE_REG,
//     NUM_CKPT, M_EXT, MUL_DSP, BP_EN, BTB_ENTRIES, BHT_ENTRIES, DISPATCH_W,
//     COMMIT_W, A_EXT: gyrfalcon_core's.
//   - ICACHE_BYTES, ICACHE_LINE: I$ geometry (peregrine P9: 4096, 64).
//   - AXI_DW: fabric data width, and amber's BUS_WIDTH: 64 (the fetch pair
//     needs a 64-bit beat).
//   - DC_SETS, DC_WAYS, DC_LINE: amber geometry (128 / 4 / 64 = 32 KiB).
//   - AXI_IW: per-master id width; the fabric id is AXI_IW + 2.
//   - MTIME_DIV: CLINT clocks per mtime tick.
//   - UC_BASE, UC_MASK: the uncached window.
//
// Notes:
//   - tb_irq_software / tb_irq_timer and dc_clean_req are TB hooks; a
//     system ties them to 0.
//   - dobs_* observe the D side at the accept (one beat per accepted load
//     or store), for the TB's tohost detector and write count.
//
// Related Modules:
//   - gyrfalcon_core, rv32_icache, rv32_clint, rv32_uc_axi, rv32_axi4_arb,
//     amber_top (cache-ip/amber-mesi-l1); peregrine_top, the in-order twin

`timescale 1ns / 1ps

`include "reset_defs.svh"

module gyrfalcon_top #(
    parameter logic [31:0] RESET_ADDR     = 32'h0000_0000,
    parameter int          DISPATCH_W     = 2,
    parameter int          COMMIT_W       = 2,
    parameter int          NUM_PREGS      = 64,
    parameter int          ROB_ENTRIES    = 32,
    parameter int          SB_ENTRIES     = 8,
    parameter int          RECOVERY_MODE  = 1,
    parameter int          NUM_CKPT       = 4,
    parameter bit          RESTORE_REG    = 1'b0,
    parameter bit          M_EXT          = 1'b1,
    parameter bit          A_EXT          = 1'b0,
    parameter bit          MUL_DSP        = 1'b1,
    parameter bit          BP_EN          = 1'b1,
    parameter int          BTB_ENTRIES    = 32,
    parameter int          BHT_ENTRIES    = 256,
    parameter int          ICACHE_BYTES   = 4096,
    parameter int          ICACHE_LINE    = 64,
    parameter int          AXI_DW         = 64,
    parameter int          AXI_IW         = 4,
    parameter int          MTIME_DIV      = 1,
    parameter int          DC_SETS        = 128,
    parameter int          DC_WAYS        = 4,
    parameter int          DC_LINE        = 64,
    parameter logic [31:0] UC_BASE        = 32'h1000_0000,
    parameter logic [31:0] UC_MASK        = 32'hF000_0000,
    localparam int         FIW            = AXI_IW + 2,
    localparam int         STRBW          = AXI_DW / 8,
    localparam int         RW             = $clog2(ROB_ENTRIES)
) (
    input  logic                clk,
    input  logic                rst_n,
    input  logic                irq_external,
    // Test hook: ORed into the CLINT's software / timer interrupts.  Tie 0.
    input  logic                tb_irq_software,
    input  logic                tb_irq_timer,
    // D$ clean hook (TB / debug): hold high to clean amber; dc_clean_done is
    // high from the clean's completion until dc_clean_req drops.  Tie 0.
    input  logic                dc_clean_req,
    output logic                dc_clean_done,

    // Fabric AXI4 master
    output logic [FIW-1:0]      m_axi_arid,
    output logic [31:0]         m_axi_araddr,
    output logic [7:0]          m_axi_arlen,
    output logic [2:0]          m_axi_arsize,
    output logic [1:0]          m_axi_arburst,
    output logic                m_axi_arlock,
    output logic [3:0]          m_axi_arcache,
    output logic [2:0]          m_axi_arprot,
    output logic [3:0]          m_axi_arqos,
    output logic [3:0]          m_axi_arregion,
    output logic                m_axi_arvalid,
    input  logic                m_axi_arready,
    input  logic [FIW-1:0]      m_axi_rid,
    input  logic [AXI_DW-1:0]   m_axi_rdata,
    input  logic [1:0]          m_axi_rresp,
    input  logic                m_axi_rlast,
    input  logic                m_axi_rvalid,
    output logic                m_axi_rready,
    output logic [FIW-1:0]      m_axi_awid,
    output logic [31:0]         m_axi_awaddr,
    output logic [7:0]          m_axi_awlen,
    output logic [2:0]          m_axi_awsize,
    output logic [1:0]          m_axi_awburst,
    output logic                m_axi_awlock,
    output logic [3:0]          m_axi_awcache,
    output logic [2:0]          m_axi_awprot,
    output logic [3:0]          m_axi_awqos,
    output logic [3:0]          m_axi_awregion,
    output logic                m_axi_awvalid,
    input  logic                m_axi_awready,
    output logic [AXI_DW-1:0]   m_axi_wdata,
    output logic [STRBW-1:0]    m_axi_wstrb,
    output logic                m_axi_wlast,
    output logic                m_axi_wvalid,
    input  logic                m_axi_wready,
    input  logic [FIW-1:0]      m_axi_bid,
    input  logic [1:0]          m_axi_bresp,
    input  logic                m_axi_bvalid,
    output logic                m_axi_bready,

    // D-side observation (TB): one beat per accepted load or store
    output logic                dobs_valid,
    output logic [31:0]         dobs_addr,
    output logic [3:0]          dobs_wstrb,
    output logic [31:0]         dobs_wdata,

    // RVFI, NRET = COMMIT_W, slot 0 older (gyrfalcon_core's)
    output logic [COMMIT_W-1:0]        rvfi_valid,
    output logic [COMMIT_W-1:0][63:0]  rvfi_order,
    output logic [COMMIT_W-1:0][31:0]  rvfi_pc_rdata,
    output logic [COMMIT_W-1:0][31:0]  rvfi_pc_wdata,
    output logic [COMMIT_W-1:0][31:0]  rvfi_insn,
    output logic [COMMIT_W-1:0]        rvfi_trap,
    output logic [COMMIT_W-1:0][4:0]   rvfi_rs1_addr,
    output logic [COMMIT_W-1:0][4:0]   rvfi_rs2_addr,
    output logic [COMMIT_W-1:0][31:0]  rvfi_rs1_rdata,
    output logic [COMMIT_W-1:0][31:0]  rvfi_rs2_rdata,
    output logic [COMMIT_W-1:0][4:0]   rvfi_rd_addr,
    output logic [COMMIT_W-1:0][31:0]  rvfi_rd_wdata,
    output logic [COMMIT_W-1:0][31:0]  rvfi_mem_addr,
    output logic [COMMIT_W-1:0][3:0]   rvfi_mem_rmask,
    output logic [COMMIT_W-1:0][3:0]   rvfi_mem_wmask,
    output logic [COMMIT_W-1:0][31:0]  rvfi_mem_rdata,
    output logic [COMMIT_W-1:0][31:0]  rvfi_mem_wdata,
    output logic [COMMIT_W-1:0][31:0]  rvfi_trap_cause,
    output logic [COMMIT_W-1:0]        rvfi_bp_pred_taken,
    output logic [COMMIT_W-1:0][31:0]  rvfi_bp_pred_target,
    output logic [COMMIT_W-1:0]        rvfi_bp_mispredict,
    output logic [COMMIT_W-1:0][RW-1:0] rvfi_rob_idx,
    output logic [COMMIT_W-1:0][15:0]  rvfi_iss_seq,
    output logic [COMMIT_W-1:0][15:0]  rvfi_dsp_lat
);

    localparam int NM       = 3;
    localparam int M_IC     = 0;     // arbiter port: I$ refill
    localparam int M_DC     = 1;     // arbiter port: D$ (amber)
    localparam int M_UC     = 2;     // arbiter port: uncached

    localparam logic [15:0] CLINT_HI = 16'h0200;

    initial begin
        if (AXI_DW != 64)
            $error("gyrfalcon_top: AXI_DW must be 64 (the I$ fetch pair is one beat)");
    end

    // Same synchronized reset the core uses internally, for the wrapper's
    // own state.
    logic w_aresetn;
    reset_sync #(
        .N             (3),
        .KEEP_ATTRS    (1'b1),
        .IN_ACTIVE_LOW (1'b1),
        .OUT_ACTIVE_LOW(1'b1),
        .ASYNC_ASSERT  (1'b1)
    ) u_rst_sync (
        .clk     (clk),
        .rst_n   (rst_n),
        .sync_rst_n (w_aresetn)
    );

    // -----------------------------------------------------------------
    // Fabric master ports (flattened for the arbiter)
    // -----------------------------------------------------------------
    logic [NM*AXI_IW-1:0] s_arid, s_rid, s_awid, s_bid;
    logic [NM*32-1:0]     s_araddr, s_awaddr;
    logic [NM*8-1:0]      s_arlen, s_awlen;
    logic [NM*3-1:0]      s_arsize, s_awsize;
    logic [NM*2-1:0]      s_arburst, s_awburst, s_rresp, s_bresp;
    logic [NM-1:0]        s_arvalid, s_arready, s_rlast, s_rvalid, s_rready;
    logic [NM-1:0]        s_awvalid, s_awready, s_wlast, s_wvalid, s_wready;
    logic [NM-1:0]        s_bvalid, s_bready;
    logic [NM*AXI_DW-1:0] s_rdata, s_wdata;
    logic [NM*STRBW-1:0]  s_wstrb;

    // -----------------------------------------------------------------
    // Core
    // -----------------------------------------------------------------
    logic [31:0] w_imem_addr;
    logic [31:0] w_imem_addr_next;
    logic [63:0] w_imem_rdata;
    logic        w_ic_stall;
    logic        w_ic_fault;
    logic        w_dreq;           // the core presents a request
    logic        w_dready;         // ... and it is taken
    logic [31:0] w_daddr;
    logic [3:0]  w_dwstrb;
    logic [31:0] w_dwdata;
    logic        w_drsp_valid;     // the response to the access in flight
    logic [31:0] w_drsp_word;
    logic        w_drsp_err;
    logic        w_fencei_req;
    logic        w_fencei_done;
    logic        w_irq_software;
    logic        w_irq_timer;
    logic        w_be_valid;       // the merged bus-error report
    logic [31:0] w_be_info;
    logic        w_be_clear;

    gyrfalcon_core #(
        .RESET_ADDR    (RESET_ADDR),
        .DISPATCH_W    (DISPATCH_W),
        .COMMIT_W      (COMMIT_W),
        .NUM_PREGS     (NUM_PREGS),
        .ROB_ENTRIES   (ROB_ENTRIES),
        .SB_ENTRIES    (SB_ENTRIES),
        .RECOVERY_MODE (RECOVERY_MODE),
        .NUM_CKPT      (NUM_CKPT),
        .RESTORE_REG   (RESTORE_REG),
        .M_EXT         (M_EXT),
        .A_EXT         (A_EXT),
        .MUL_DSP       (MUL_DSP),
        .BP_EN         (BP_EN),
        .BTB_ENTRIES   (BTB_ENTRIES),
        .BHT_ENTRIES   (BHT_ENTRIES),
        .CACHE_EN      (1'b1),
        .UC_BASE       (UC_BASE),
        .UC_MASK       (UC_MASK)
    ) u_core (
        .clk                 (clk),
        .rst_n               (rst_n),
        .mem_wait            (1'b0),
        .imem_addr           (w_imem_addr),
        .imem_addr_next      (w_imem_addr_next),
        .imem_rdata          (w_imem_rdata),
        .imem_stall          (w_ic_stall),
        .imem_fault          (w_ic_fault),
        .dmem_req            (w_dreq),
        .dmem_ready          (w_dready),
        .dmem_addr           (w_daddr),
        .dmem_rdata          (w_drsp_word),
        .dmem_rvalid         (w_drsp_valid),
        .dmem_rerr           (w_drsp_err),
        .dmem_wstrb          (w_dwstrb),
        .dmem_wdata          (w_dwdata),
        .fencei_req          (w_fencei_req),
        .fencei_done         (w_fencei_done),
        .irq_software        (w_irq_software | tb_irq_software),
        .irq_timer           (w_irq_timer | tb_irq_timer),
        .irq_external        (irq_external),
        .irq_buserr          (w_be_valid),
        .buserr_info         (w_be_info),
        .buserr_clear        (w_be_clear),
        .rvfi_valid          (rvfi_valid),
        .rvfi_order          (rvfi_order),
        .rvfi_pc_rdata       (rvfi_pc_rdata),
        .rvfi_pc_wdata       (rvfi_pc_wdata),
        .rvfi_insn           (rvfi_insn),
        .rvfi_trap           (rvfi_trap),
        .rvfi_rs1_addr       (rvfi_rs1_addr),
        .rvfi_rs2_addr       (rvfi_rs2_addr),
        .rvfi_rs1_rdata      (rvfi_rs1_rdata),
        .rvfi_rs2_rdata      (rvfi_rs2_rdata),
        .rvfi_rd_addr        (rvfi_rd_addr),
        .rvfi_rd_wdata       (rvfi_rd_wdata),
        .rvfi_mem_addr       (rvfi_mem_addr),
        .rvfi_mem_rmask      (rvfi_mem_rmask),
        .rvfi_mem_wmask      (rvfi_mem_wmask),
        .rvfi_mem_rdata      (rvfi_mem_rdata),
        .rvfi_mem_wdata      (rvfi_mem_wdata),
        .rvfi_trap_cause     (rvfi_trap_cause),
        .rvfi_bp_pred_taken  (rvfi_bp_pred_taken),
        .rvfi_bp_pred_target (rvfi_bp_pred_target),
        .rvfi_bp_mispredict  (rvfi_bp_mispredict),
        .rvfi_rob_idx        (rvfi_rob_idx),
        .rvfi_iss_seq        (rvfi_iss_seq),
        .rvfi_dsp_lat        (rvfi_dsp_lat)
    );

    // -----------------------------------------------------------------
    // I$ (FETCH_W = 2: the pair; PC_FREE = 1: the core is never held)
    // -----------------------------------------------------------------
    logic w_ic_inv_req;
    logic w_ic_inv_ack;

    rv32_icache #(
        .FETCH_W    (2),
        .SIZE_BYTES (ICACHE_BYTES),
        .LINE_BYTES (ICACHE_LINE),
        .AXI_DW     (AXI_DW),
        .AXI_IW     (AXI_IW),
        .PC_FREE    (1'b1)
    ) u_icache (
        .clk             (clk),
        .rst_n           (w_aresetn),
        .fetch_addr      (w_imem_addr),
        .fetch_addr_next_nw (w_imem_addr_next),
        .hold            (1'b0),
        .fetch_rdata     (w_imem_rdata),
        .fetch_fault     (w_ic_fault),
        .stall           (w_ic_stall),
        .inv_req         (w_ic_inv_req),
        .inv_ack         (w_ic_inv_ack),
        .m_axi_arid      (s_arid[M_IC*AXI_IW +: AXI_IW]),
        .m_axi_araddr    (s_araddr[M_IC*32 +: 32]),
        .m_axi_arlen     (s_arlen[M_IC*8 +: 8]),
        .m_axi_arsize    (s_arsize[M_IC*3 +: 3]),
        .m_axi_arburst   (s_arburst[M_IC*2 +: 2]),
        .m_axi_arvalid   (s_arvalid[M_IC]),
        .m_axi_arready   (s_arready[M_IC]),
        .m_axi_rid       (s_rid[M_IC*AXI_IW +: AXI_IW]),
        .m_axi_rdata     (s_rdata[M_IC*AXI_DW +: AXI_DW]),
        .m_axi_rresp     (s_rresp[M_IC*2 +: 2]),
        .m_axi_rlast     (s_rlast[M_IC]),
        .m_axi_rvalid    (s_rvalid[M_IC]),
        .m_axi_rready    (s_rready[M_IC])
    );

    // The I$ never writes.
    assign s_awid[M_IC*AXI_IW +: AXI_IW] = '0;
    assign s_awaddr[M_IC*32 +: 32]       = '0;
    assign s_awlen[M_IC*8 +: 8]          = '0;
    assign s_awsize[M_IC*3 +: 3]         = '0;
    assign s_awburst[M_IC*2 +: 2]        = '0;
    assign s_awvalid[M_IC]               = 1'b0;
    assign s_wdata[M_IC*AXI_DW +: AXI_DW] = '0;
    assign s_wstrb[M_IC*STRBW +: STRBW]  = '0;
    assign s_wlast[M_IC]                 = 1'b0;
    assign s_wvalid[M_IC]                = 1'b0;
    assign s_bready[M_IC]                = 1'b1;

    // -----------------------------------------------------------------
    // fence.i sequence and the clean engine's sources
    // -----------------------------------------------------------------
    logic r_fi_clean_done;     // fence.i's clean is done
    logic r_fi_done;           // ... and the I$ invalidate
    logic r_ext_done;
    logic w_fi_clean_want;
    logic w_ext_busy;
    logic w_cl_done;

    assign w_fi_clean_want = w_fencei_req & ~r_fi_clean_done;
    assign w_ic_inv_req    = w_fencei_req & r_fi_clean_done & ~r_fi_done;
    assign w_fencei_done   = w_fencei_req & r_fi_done;
    assign w_ext_busy      = dc_clean_req & ~r_ext_done;
    assign dc_clean_done   = dc_clean_req & r_ext_done;

    // -----------------------------------------------------------------
    // D side: decode, accept, response routing
    // -----------------------------------------------------------------
    typedef enum logic [1:0] { T_CLINT = 2'd0, T_UC = 2'd1, T_DC = 2'd2 } tgt_e;
    tgt_e r_tgt;
    tgt_e w_tgt;
    assign w_tgt = (w_daddr[31:16] == CLINT_HI)       ? T_CLINT :
                   ((w_daddr & UC_MASK) == UC_BASE)    ? T_UC    : T_DC;

    logic        r_outstanding;   // an accepted access awaits its response
    logic        r_out_we;        // ... and it is a store
    logic [31:0] r_out_addr;
    logic        w_cl_want;       // a clean is wanted: the core's requests wait
    logic        w_tgt_ready;
    logic        w_dhs;
    logic        w_rsp_valid;
    logic [31:0] w_rsp_rdata;
    logic        w_rsp_err;

    // The core presents one request at a time, only with nothing in flight
    // or the in-flight access's response arriving (its LSU's rule).
    assign w_cl_want = w_fi_clean_want | w_ext_busy;
    assign w_dready  = w_tgt_ready & ~w_cl_want;
    assign w_dhs     = w_dreq & w_dready;

    assign w_drsp_valid = w_rsp_valid & r_outstanding;
    assign w_drsp_err   = w_rsp_err;

    // CLINT
    logic        w_clint_rsp_valid;
    logic [31:0] w_clint_rsp_rdata;

    rv32_clint #(
        .MTIME_DIV (MTIME_DIV)
    ) u_clint (
        .clk          (clk),
        .rst_n        (w_aresetn),
        .req_valid    (w_dhs & (w_tgt == T_CLINT)),
        .req_addr     (w_daddr[15:0]),
        .req_we       (|w_dwstrb),
        .req_wstrb    (w_dwstrb),
        .req_wdata    (w_dwdata),
        .rsp_valid    (w_clint_rsp_valid),
        .rsp_rdata    (w_clint_rsp_rdata),
        .irq_software (w_irq_software),
        .irq_timer    (w_irq_timer)
    );

    // Uncached port
    logic        w_dvalid;
    logic        w_uc_req_valid;
    logic        w_uc_req_ready;
    logic        w_uc_rsp_valid;
    logic [31:0] w_uc_rsp_rdata;
    logic        w_uc_rsp_err;
    assign w_dvalid       = w_dreq & ~w_cl_want;
    assign w_uc_req_valid = w_dvalid & (w_tgt == T_UC);

    rv32_uc_axi #(
        .AXI_DW (AXI_DW),
        .AXI_IW (AXI_IW)
    ) u_uc (
        .clk           (clk),
        .rst_n         (w_aresetn),
        .req_valid     (w_uc_req_valid),
        .req_ready     (w_uc_req_ready),
        .req_addr      (w_daddr),
        .req_we        (|w_dwstrb),
        .req_wstrb     (w_dwstrb),
        .req_wdata     (w_dwdata),
        .rsp_valid     (w_uc_rsp_valid),
        .rsp_rdata     (w_uc_rsp_rdata),
        .rsp_err       (w_uc_rsp_err),
        .m_axi_arid    (s_arid[M_UC*AXI_IW +: AXI_IW]),
        .m_axi_araddr  (s_araddr[M_UC*32 +: 32]),
        .m_axi_arlen   (s_arlen[M_UC*8 +: 8]),
        .m_axi_arsize  (s_arsize[M_UC*3 +: 3]),
        .m_axi_arburst (s_arburst[M_UC*2 +: 2]),
        .m_axi_arvalid (s_arvalid[M_UC]),
        .m_axi_arready (s_arready[M_UC]),
        .m_axi_rid     (s_rid[M_UC*AXI_IW +: AXI_IW]),
        .m_axi_rdata   (s_rdata[M_UC*AXI_DW +: AXI_DW]),
        .m_axi_rresp   (s_rresp[M_UC*2 +: 2]),
        .m_axi_rlast   (s_rlast[M_UC]),
        .m_axi_rvalid  (s_rvalid[M_UC]),
        .m_axi_rready  (s_rready[M_UC]),
        .m_axi_awid    (s_awid[M_UC*AXI_IW +: AXI_IW]),
        .m_axi_awaddr  (s_awaddr[M_UC*32 +: 32]),
        .m_axi_awlen   (s_awlen[M_UC*8 +: 8]),
        .m_axi_awsize  (s_awsize[M_UC*3 +: 3]),
        .m_axi_awburst (s_awburst[M_UC*2 +: 2]),
        .m_axi_awvalid (s_awvalid[M_UC]),
        .m_axi_awready (s_awready[M_UC]),
        .m_axi_wdata   (s_wdata[M_UC*AXI_DW +: AXI_DW]),
        .m_axi_wstrb   (s_wstrb[M_UC*STRBW +: STRBW]),
        .m_axi_wlast   (s_wlast[M_UC]),
        .m_axi_wvalid  (s_wvalid[M_UC]),
        .m_axi_wready  (s_wready[M_UC]),
        .m_axi_bid     (s_bid[M_UC*AXI_IW +: AXI_IW]),
        .m_axi_bresp   (s_bresp[M_UC*2 +: 2]),
        .m_axi_bvalid  (s_bvalid[M_UC]),
        .m_axi_bready  (s_bready[M_UC])
    );

    // -----------------------------------------------------------------
    // D$: amber
    // -----------------------------------------------------------------
    localparam int DC_REQ_W = 1 + 32 + 1 + STRBW + AXI_DW;   // MAINT_EN=1
    localparam int LANES    = AXI_DW / 32;
    localparam int LANE_W   = (LANES > 1) ? $clog2(LANES) : 1;

    logic                 w_dc_req_valid;
    logic                 w_dc_req_ready;
    logic [DC_REQ_W-1:0]  w_dc_req_data;
    logic                 w_dc_rsp_valid_raw;
    logic [AXI_DW:0]      w_dc_rsp_full;    // {err, beat} (amber BUS_ERR_EN)
    logic [AXI_DW-1:0]    w_dc_rsp_data;
    logic                 w_dc_rsp_err;
    logic [31:0]          w_dc_rsp_word;
    logic                 w_wb_err_valid;   // amber's sticky write-back error
    logic [31:0]          w_wb_err_addr;
    logic                 w_wb_err_ovf;

    // Clean engine: issue when wanted and nothing is in flight; done on
    // amber's response to it.
    logic r_cl_wait;
    logic w_cl_valid;
    assign w_cl_valid = w_cl_want & ~r_cl_wait & ~r_outstanding;
    assign w_cl_done  = r_cl_wait & w_dc_rsp_valid_raw;

    // Lane placement of the 32-bit word on amber's beat.
    logic [LANE_W-1:0]    w_lane;
    logic [LANE_W-1:0]    r_lane;
    logic [STRBW-1:0]     w_dc_be;
    logic [AXI_DW-1:0]    w_dc_wdata;
    assign w_lane        = w_daddr[2 +: LANE_W];
    assign w_dc_be       = STRBW'(w_dwstrb) << (4 * w_lane);
    assign w_dc_wdata    = {LANES{w_dwdata}};
    assign w_dc_rsp_data = w_dc_rsp_full[AXI_DW-1:0];
    assign w_dc_rsp_err  = w_dc_rsp_full[AXI_DW];
    assign w_dc_rsp_word = w_dc_rsp_data[32 * r_lane +: 32];

    // The clean and a core access never coincide: while a clean is wanted
    // the core's request is not presented (w_dvalid).
    assign w_dc_req_valid = w_cl_valid | (w_dvalid & (w_tgt == T_DC));
    assign w_dc_req_data  = w_cl_valid
        ? {1'b1, 32'd0, 1'b0, {STRBW{1'b0}}, {AXI_DW{1'b0}}}
        : {1'b0, w_daddr, (|w_dwstrb), w_dc_be, w_dc_wdata};

    amber_top #(
        .ADDR_WIDTH     (32),
        .SETS           (DC_SETS),
        .WAYS           (DC_WAYS),
        .LINE_BYTES     (DC_LINE),
        .BUS_WIDTH      (AXI_DW),
        .AXI_ID_WIDTH   (AXI_IW),
        .AXI_USER_WIDTH (1),
        .USE_MONITOR    (1'b0),
        .MAINT_EN       (1'b1),
        .READ_FILL_E    (1'b1),
        .BUS_ERR_EN     (1'b1)
    ) u_dcache (
        .aclk             (clk),
        .aresetn          (w_aresetn),
        .cpu_req_wr_valid (w_dc_req_valid),
        .cpu_req_wr_ready (w_dc_req_ready),
        .cpu_req_wr_data  (w_dc_req_data),
        .cpu_rsp_rd_valid (w_dc_rsp_valid_raw),
        .cpu_rsp_rd_ready (1'b1),
        .cpu_rsp_rd_data  (w_dc_rsp_full),
        .m_axi_arid       (s_arid[M_DC*AXI_IW +: AXI_IW]),
        .m_axi_araddr     (s_araddr[M_DC*32 +: 32]),
        .m_axi_arlen      (s_arlen[M_DC*8 +: 8]),
        .m_axi_arsize     (s_arsize[M_DC*3 +: 3]),
        .m_axi_arburst    (s_arburst[M_DC*2 +: 2]),
        .m_axi_arlock     (),
        .m_axi_arcache    (),
        .m_axi_arprot     (),
        .m_axi_arqos      (),
        .m_axi_arregion   (),
        .m_axi_aruser     (),
        .m_axi_arvalid    (s_arvalid[M_DC]),
        .m_axi_arready    (s_arready[M_DC]),
        .m_axi_rid        (s_rid[M_DC*AXI_IW +: AXI_IW]),
        .m_axi_rdata      (s_rdata[M_DC*AXI_DW +: AXI_DW]),
        .m_axi_rresp      (s_rresp[M_DC*2 +: 2]),
        .m_axi_rlast      (s_rlast[M_DC]),
        .m_axi_ruser      (1'b0),
        .m_axi_rvalid     (s_rvalid[M_DC]),
        .m_axi_rready     (s_rready[M_DC]),
        .m_axi_awid       (s_awid[M_DC*AXI_IW +: AXI_IW]),
        .m_axi_awaddr     (s_awaddr[M_DC*32 +: 32]),
        .m_axi_awlen      (s_awlen[M_DC*8 +: 8]),
        .m_axi_awsize     (s_awsize[M_DC*3 +: 3]),
        .m_axi_awburst    (s_awburst[M_DC*2 +: 2]),
        .m_axi_awlock     (),
        .m_axi_awcache    (),
        .m_axi_awprot     (),
        .m_axi_awqos      (),
        .m_axi_awregion   (),
        .m_axi_awuser     (),
        .m_axi_awvalid    (s_awvalid[M_DC]),
        .m_axi_awready    (s_awready[M_DC]),
        .m_axi_wdata      (s_wdata[M_DC*AXI_DW +: AXI_DW]),
        .m_axi_wstrb      (s_wstrb[M_DC*STRBW +: STRBW]),
        .m_axi_wlast      (s_wlast[M_DC]),
        .m_axi_wuser      (),
        .m_axi_wvalid     (s_wvalid[M_DC]),
        .m_axi_wready     (s_wready[M_DC]),
        .m_axi_bid        (s_bid[M_DC*AXI_IW +: AXI_IW]),
        .m_axi_bresp      (s_bresp[M_DC*2 +: 2]),
        .m_axi_buser      (1'b0),
        .m_axi_bvalid     (s_bvalid[M_DC]),
        .m_axi_bready     (s_bready[M_DC]),
        // ACE snoop: one core, no snoop ever arrives
        .m_axi_acaddr     (32'd0),
        .m_axi_acsnoop    (4'd0),
        .m_axi_acprot     (3'd0),
        .m_axi_acvalid    (1'b0),
        .m_axi_acready    (),
        .m_axi_crresp     (),
        .m_axi_crvalid    (),
        .m_axi_crready    (1'b1),
        .m_axi_cddata     (),
        .m_axi_cdlast     (),
        .m_axi_cdvalid    (),
        .m_axi_cdready    (1'b1),
        .coh_req_valid    (),
        .coh_req_addr     (),
        .coh_req_type     (),
        .i_mon_time       (64'd0),
        .mon_valid        (),
        .mon_ready        (1'b1),
        .mon_packet       (),
        .mon_timestamp    (),
        .wb_err_valid     (w_wb_err_valid),
        .wb_err_addr      (w_wb_err_addr),
        .wb_err_ovf       (w_wb_err_ovf),
        .wb_err_clear     (w_be_clear),
        .init_busy        (),
        .ctrl_state       ()
    );

    // Ready and response, by target
    always_comb begin
        unique case (w_tgt)
            T_CLINT: w_tgt_ready = 1'b1;
            T_DC:    w_tgt_ready = w_dc_req_ready;
            default: w_tgt_ready = w_uc_req_ready;
        endcase
        unique case (r_tgt)
            T_CLINT: begin
                w_rsp_valid = w_clint_rsp_valid;
                w_rsp_rdata = w_clint_rsp_rdata;
                w_rsp_err   = 1'b0;            // the CLINT never errs
            end
            T_DC: begin
                w_rsp_valid = w_dc_rsp_valid_raw;
                w_rsp_rdata = w_dc_rsp_word;
                w_rsp_err   = w_dc_rsp_err;
            end
            default: begin
                w_rsp_valid = w_uc_rsp_valid;
                w_rsp_rdata = w_uc_rsp_rdata;
                w_rsp_err   = w_uc_rsp_err;
            end
        endcase
    end
    assign w_drsp_word = w_rsp_rdata;

    // Store bus errors (imprecise): sticky, merged with amber's write-back
    // error into one report.
    logic        r_se_valid;
    logic [31:0] r_se_addr;
    logic        r_se_ovf;
    logic        w_se_set;
    assign w_se_set   = w_drsp_valid & r_out_we & w_rsp_err;
    assign w_be_valid = w_wb_err_valid | r_se_valid;
    assign w_be_info  = {(w_wb_err_valid ? w_wb_err_addr[31:2] : r_se_addr[31:2]),
                         (w_wb_err_ovf | r_se_ovf | (w_wb_err_valid & r_se_valid)),
                         w_be_valid};

    `ALWAYS_FF_RST(clk, w_aresetn,
        if (`RST_ASSERTED(w_aresetn)) begin
            r_outstanding   <= 1'b0;
            r_out_we        <= 1'b0;
            r_out_addr      <= '0;
            r_tgt           <= T_CLINT;
            r_lane          <= '0;
            r_fi_clean_done <= 1'b0;
            r_fi_done       <= 1'b0;
            r_ext_done      <= 1'b0;
            r_cl_wait       <= 1'b0;
            r_se_valid      <= 1'b0;
            r_se_addr       <= '0;
            r_se_ovf        <= 1'b0;
        end else begin
            // One access in flight: set on accept, cleared by its response
            // (an accept in the response's cycle keeps it set).
            if (w_dhs) begin
                r_outstanding <= 1'b1;
                r_out_we      <= |w_dwstrb;
                r_out_addr    <= w_daddr;
                r_tgt         <= w_tgt;
                r_lane        <= w_lane;
            end else if (w_rsp_valid) begin
                r_outstanding <= 1'b0;
            end
            // fence.i progress, cleared when the core commits it.
            if (!w_fencei_req) begin
                r_fi_clean_done <= 1'b0;
                r_fi_done       <= 1'b0;
            end else begin
                if (w_cl_done)    r_fi_clean_done <= 1'b1;
                if (w_ic_inv_ack) r_fi_done       <= 1'b1;
            end
            // The clean engine: one clean-all in flight.  A clean finishing
            // satisfies every source pending at the time.
            if (w_cl_valid && w_dc_req_ready) begin
                r_cl_wait <= 1'b1;
            end else if (w_cl_done) begin
                r_cl_wait <= 1'b0;
            end
            if (!dc_clean_req) begin
                r_ext_done <= 1'b0;
            end else if (w_cl_done) begin
                r_ext_done <= 1'b1;
            end
            // Store bus error: a write to mbuserr clears it (and amber's).
            if (w_be_clear) begin
                r_se_valid <= 1'b0;
                r_se_ovf   <= 1'b0;
            end else if (w_se_set) begin
                if (r_se_valid || w_wb_err_valid) r_se_ovf <= 1'b1;
                if (!r_se_valid) begin
                    r_se_valid <= 1'b1;
                    r_se_addr  <= r_out_addr;
                end
            end
        end
    )

    assign dobs_valid = w_dhs;
    assign dobs_addr  = w_daddr;
    assign dobs_wstrb = w_dwstrb;
    assign dobs_wdata = w_dwdata;

    // -----------------------------------------------------------------
    // Arbiter onto the fabric
    // -----------------------------------------------------------------
    rv32_axi4_arb #(
        .NM     (NM),
        .AXI_DW (AXI_DW),
        .AXI_IW (AXI_IW)
    ) u_arb (
        .clk            (clk),
        .rst_n          (w_aresetn),
        .s_axi_arid     (s_arid),
        .s_axi_araddr   (s_araddr),
        .s_axi_arlen    (s_arlen),
        .s_axi_arsize   (s_arsize),
        .s_axi_arburst  (s_arburst),
        .s_axi_arvalid  (s_arvalid),
        .s_axi_arready  (s_arready),
        .s_axi_rid      (s_rid),
        .s_axi_rdata    (s_rdata),
        .s_axi_rresp    (s_rresp),
        .s_axi_rlast    (s_rlast),
        .s_axi_rvalid   (s_rvalid),
        .s_axi_rready   (s_rready),
        .s_axi_awid     (s_awid),
        .s_axi_awaddr   (s_awaddr),
        .s_axi_awlen    (s_awlen),
        .s_axi_awsize   (s_awsize),
        .s_axi_awburst  (s_awburst),
        .s_axi_awvalid  (s_awvalid),
        .s_axi_awready  (s_awready),
        .s_axi_wdata    (s_wdata),
        .s_axi_wstrb    (s_wstrb),
        .s_axi_wlast    (s_wlast),
        .s_axi_wvalid   (s_wvalid),
        .s_axi_wready   (s_wready),
        .s_axi_bid      (s_bid),
        .s_axi_bresp    (s_bresp),
        .s_axi_bvalid   (s_bvalid),
        .s_axi_bready   (s_bready),
        .m_axi_arid     (m_axi_arid),
        .m_axi_araddr   (m_axi_araddr),
        .m_axi_arlen    (m_axi_arlen),
        .m_axi_arsize   (m_axi_arsize),
        .m_axi_arburst  (m_axi_arburst),
        .m_axi_arlock   (m_axi_arlock),
        .m_axi_arcache  (m_axi_arcache),
        .m_axi_arprot   (m_axi_arprot),
        .m_axi_arqos    (m_axi_arqos),
        .m_axi_arregion (m_axi_arregion),
        .m_axi_arvalid  (m_axi_arvalid),
        .m_axi_arready  (m_axi_arready),
        .m_axi_rid      (m_axi_rid),
        .m_axi_rdata    (m_axi_rdata),
        .m_axi_rresp    (m_axi_rresp),
        .m_axi_rlast    (m_axi_rlast),
        .m_axi_rvalid   (m_axi_rvalid),
        .m_axi_rready   (m_axi_rready),
        .m_axi_awid     (m_axi_awid),
        .m_axi_awaddr   (m_axi_awaddr),
        .m_axi_awlen    (m_axi_awlen),
        .m_axi_awsize   (m_axi_awsize),
        .m_axi_awburst  (m_axi_awburst),
        .m_axi_awlock   (m_axi_awlock),
        .m_axi_awcache  (m_axi_awcache),
        .m_axi_awprot   (m_axi_awprot),
        .m_axi_awqos    (m_axi_awqos),
        .m_axi_awregion (m_axi_awregion),
        .m_axi_awvalid  (m_axi_awvalid),
        .m_axi_awready  (m_axi_awready),
        .m_axi_wdata    (m_axi_wdata),
        .m_axi_wstrb    (m_axi_wstrb),
        .m_axi_wlast    (m_axi_wlast),
        .m_axi_wvalid   (m_axi_wvalid),
        .m_axi_wready   (m_axi_wready),
        .m_axi_bid      (m_axi_bid),
        .m_axi_bresp    (m_axi_bresp),
        .m_axi_bvalid   (m_axi_bvalid),
        .m_axi_bready   (m_axi_bready)
    );

    logic w_unused;
    // The I$ never writes, so its B channel is unused.
    assign w_unused = &{1'b0, s_bid[M_IC*AXI_IW +: AXI_IW], s_bresp[M_IC*2 +: 2]};

endmodule : gyrfalcon_top

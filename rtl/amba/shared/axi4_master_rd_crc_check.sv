// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: axi4_master_rd_crc_check
// Purpose: Master-side read driver + integrity checker for memory-controller
//          characterization. Walks the SAME algorithmic address mix
//          (via dma_address_gen) and the SAME LFSR seed schedule as
//          axi4_master_wr_injector, so the returned R beats can be
//          compared bit-for-bit against the locally-regenerated pattern.
//          Accumulates a CRC-32 over the RECEIVED data (lane 0 of each beat,
//          inverted if any beat's lanes disagree) so the harness can also
//          compare actual_crc against the writer's expected_crc. A start
//          clears every run-scoped result, o_err_bits included.
//
// Documentation: projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/README.md
// Subsystem: amba (shared characterization harness blocks)
//
// Author: sean galloway
// Created: 2026-06-25

`timescale 1ns / 1ps

`include "reset_defs.svh"

//==============================================================================
// Module: axi4_master_rd_crc_check
//==============================================================================
// Description:
//   Drives a CSR-programmed sequence of AXI4 read bursts at the FUB side of
//   `axi4_master_rd`, with addresses from `dma_address_gen`. As each R beat
//   returns it is compared against the same LFSR stream the writer used,
//   and the running CRC is accumulated over the LFSR words.
//
//   Workflow:
//     1. Software programs cfg_* (same shape as axi4_master_wr_injector)
//     2. Software pulses cfg_start.
//     3. The block walks index_0 = 0..cfg_txn_count-1 through
//        dma_address_gen, issuing one AR per index. For each AR it
//        consumes cfg_burst_len R beats and compares each to the locally-
//        regenerated LFSR pattern. A mismatch latches o_data_error.
//     4. dataint_crc accumulates over the RECEIVED rdata: lane 0 of each
//        beat, which on a clean wire is the writer's LFSR word, so
//        o_actual_crc equals the writer's o_expected_crc exactly when the
//        data is right. Any beat whose 32-bit lanes disagree (the writer
//        replicates one word across the bus) inverts the reported CRC, so
//        an upper-lane-only error still breaks the match. Before
//        memory-controllers ISSUE-011 (2026-12-05) the CRC hashed the
//        regenerated EXPECTED stream instead and "matched" on any data.
//        o_err_bits, o_beats_mismatched, o_data_error, o_rresp_error and
//        the stray-beat pair clear on an accepted cfg_start, from S_IDLE
//        or S_DONE (o_err_bits used not to: ISSUE-011; the stray pair
//        cleared only from S_IDLE: ISSUE-013).
//     5. When all cfg_txn_count bursts have completed (rlast received on
//        the last burst), cfg_done asserts.
//
//   Fully decoupled AR and R: dma_address_gen walks the descriptor on the
//   AR side and every AR is recorded in an outstanding-AR table (one slot
//   per MAX_OUTSTANDING); each R beat finds its burst there by RID. AR runs
//   as fast as arready + addr-gen pipeline allow; R consumes at the slave's
//   rvalid rate.
//   arvalid stays asserted from its first cycle to the last AR handshake
//   when cfg_rd_gap = 0. cfg_rd_gap > 0 pauses both AR and R together.
//
//   Index shaping mirrors the writer: cfg_idx1_shift / cfg_addr_lfsr
//   (TASK-049), and cfg_idx1_bit (pumice TASK-060: dimension 1 is the single
//   bit k of the index, dimension 0 the index with that bit removed, so a
//   reader programmed like the writer reads the halves in the writer's
//   order). cfg_gap_sweep makes the gap after burst n cfg_rd_gap + (n mod 8),
//   saturating at the port width, like the writer's sweep. GAP_WIDTH widens
//   the gap port like the writer's (the harness drives gap << gap_shift).
//
//   The LFSR + CRC config (seed, polynomial, width) MUST match the writer
//   side or the comparison and CRC roll-up are meaningless. The default
//   parameters here mirror axi4_master_wr_injector exactly.
//
//   ===== OUT-OF-ORDER COMPLETION (rtl/amba BUG-043, 2026-12-06) =====
//
//   AXI4 orders R only within one ID: bursts on different IDs may return in
//   any order and interleave beat by beat. Every R beat is tied to its AR
//   by RID through the outstanding-AR table (the "R path" section): per
//   slot the ARID, the burst's base address and AR ordinal, and the slot's
//   own beat count; on a shared ID only the oldest open burst is eligible
//   (AXI's same-ID order), so the match is unique. A beat no open burst
//   owns (wrong / unknown ID, over-delivery) is drained as a stray.
//   Until 2026-12-06 a second address generator popped at each RLAST tied
//   R bursts to ARs by ORDINAL instead, so a legal reorder (basalt's flush,
//   cache-ip basalt BUG-001) was counted as wrong data, in hash mode too,
//   although this header already claimed hash mode was order-free.
//
//   cfg_data_mode selects how the expected data is produced:
//     0 = LFSR phase counter. The mirror advances on every accepted R beat,
//         so the expected value depends on the ARRIVAL index, and the CRC
//         roll-up is over the received words in arrival order, which equals
//         the writer's CRC only if the beats arrive in the writer's order.
//         Valid only while R bursts return in AR order, uninterleaved (one
//         ID, or an in-order controller). The table detects the opposite:
//         a beat that does not belong to the oldest open burst clears
//         o_actual_crc_valid for the run (the CRC is refused, never reported
//         wrong), and the per-beat count of such a run is not meaningful.
//         This is the only mode that reports the CRC roll-up.
//     1 = address hash. Each beat's expected word is a pure function of its
//         byte address (its burst's base from the table plus its own beat
//         index), so the per-beat compare is exact under any legal
//         multi-ID reorder and interleave. No CRC roll-up is reported.
//     2 = fill pattern replicated across the bus; order-independent, no
//         CRC roll-up.
//   For multi-ID traffic to a DUT that may reorder, use mode 1 (or 2); use
//   mode 0 only for in-order runs that need the end-to-end CRC.
//
//   The compare runs two cycles behind the beat (table lookup, then the
//   address, then hash and compare, each stage registered); cfg_done waits
//   for it.
//==============================================================================
module axi4_master_rd_crc_check #(
    // ---- AXI ----
    parameter int SKID_DEPTH_AR = 2,
    parameter int SKID_DEPTH_R  = 4,
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_ADDR_WIDTH = 32,
    parameter int AXI_DATA_WIDTH = 64,
    parameter int AXI_USER_WIDTH = 1,

    // ---- LFSR (MUST match axi4_master_wr_injector) ----
    parameter int                    LFSR_WIDTH = 32,
    parameter logic [31:0]           LFSR_SEED  = 32'hDEADBEEF,
    parameter logic [47:0]           LFSR_TAPS  = {12'd23, 12'd3, 12'd2, 12'd1},
    // Address-index LFSR (TASK-049): taps for a maximal INDEX_WIDTH-bit
    // Fibonacci LFSR. The default is x^16+x^15+x^13+x^4+1 for INDEX_WIDTH=16;
    // another INDEX_WIDTH needs its own maximal taps here.
    parameter logic [47:0]           ADDR_LFSR_TAPS = {12'd16, 12'd15, 12'd13, 12'd4},

    // ---- CRC (MUST match axi4_master_wr_injector) ----
    parameter int                    CRC_WIDTH      = 32,
    parameter int                    CRC_DATA_WIDTH = 32,
    parameter logic [CRC_WIDTH-1:0]  CRC_POLY       = 32'h04C11DB7,
    // Reflection MUST match the slave-side blocks (CRC_REFIN/REFOUT default 1
    // there) or writer-vs-slave CRC compares can never match. The old
    // hardcoded REFIN(0)/REFOUT(0) here broke the documented interchange --
    // unnoticed while the accumulate strobe was also tied off (both sides
    // emitted constant zero).
    parameter int                    CRC_REFIN      = 1,
    parameter int                    CRC_REFOUT     = 1,
    parameter logic [CRC_WIDTH-1:0]  CRC_POLY_INIT  = '1,
    parameter logic [CRC_WIDTH-1:0]  CRC_XOROUT     = '1,

    // ---- Workload ----
    parameter int TXN_COUNT_WIDTH = 16,
    parameter int INDEX_WIDTH     = 16,
    parameter int STRIDE_WIDTH    = 24,
    // Width of cfg_rd_gap. 4 (0..15 idle cycles) is the original port and
    // every existing instance's; a wider gap lets a characterization harness
    // throttle the reader the way it throttles the writer (char_gen_unit
    // builds 11: gap << gap_shift). Mirrors axi4_master_wr_injector.GAP_WIDTH.
    parameter int GAP_WIDTH       = 4,

    // Legal-AxLEN quantum: AXI beats per DRAM burst; cfg_burst_len MUST be a
    // nonzero integer multiple of this (one AXI burst -> integer DRAM bursts).
    // Project-specific (DRAM BL x gear x device width) -> a PARAMETER. 1 =
    // unconstrained (default). A non-conforming arlen SLVERR/partial-writes at
    // the intake and the CRC read-back then mismatches. Mirror of the write gen.
    parameter int BURST_LEN_MULTIPLE = 1,
    // Cap on bursts in flight (ARs issued minus RLASTs received). The AR path
    // is otherwise decoupled and issues as fast as the slave accepts; this
    // bounds the reorder window a DUT sees from one generator.
    parameter int MAX_OUTSTANDING = 8,
    // Width of cfg_max_outstanding: enough to hold MAX_OUTSTANDING itself, so
    // the runtime dial can reach the ceiling and one value above it is still
    // representable (and clamps).
    parameter int OSW = $clog2(MAX_OUTSTANDING + 1),

    // ---- Debug observability ----
    // When > 0, instantiate a `DBG_FIFO_DEPTH`-deep gaxi_fifo_sync that
    // captures (actual_rdata, expected_data, mismatch_bit) on every R
    // beat handshake. The bench drains it via the dbg_* valid/ready
    // handshake and logs ground-truth disagreement per beat. When 0 the
    // generate block elides the FIFO and the dbg_* outputs are tied off.
    parameter int DBG_FIFO_DEPTH  = 0,

    // ---- R-to-AR match (BUG-043) ----
    // How many low ARID bits survive the fabric back to RID. An integrator
    // that overwrites the top ARID bits with its own routing index (as
    // char_gen_unit does with the generator index, GSELW bits) returns only
    // the low bits on RID; on the fabric two ARs that differ only above
    // this width ARE the same ID. The outstanding-AR table matches and
    // orders on these bits only. Default: the whole ID.
    parameter int RID_MATCH_WIDTH = AXI_ID_WIDTH,

    // ---- Aliases ----
    parameter int IW = AXI_ID_WIDTH,
    parameter int AW = AXI_ADDR_WIDTH,
    parameter int DW = AXI_DATA_WIDTH,
    parameter int UW = AXI_USER_WIDTH
) (
    input  logic                       aclk,
    input  logic                       aresetn,

    // ==========================================================================
    // Configuration — same shape as axi4_master_wr_injector so the
    // harness CSR can drive both blocks from one descriptor word.
    // ==========================================================================
    input  logic [AW-1:0]                       cfg_start_addr,
    input  logic signed [STRIDE_WIDTH-1:0]      cfg_addr_stride_0,
    input  logic signed [STRIDE_WIDTH-1:0]      cfg_addr_stride_1,
    input  logic [AW-1:0]                       cfg_addr_wrap_mask_0,
    input  logic [AW-1:0]                       cfg_addr_wrap_mask_1,

    input  logic [7:0]                          cfg_burst_len,    // beats (1..256). arlen = len-1
    input  logic [TXN_COUNT_WIDTH-1:0]          cfg_txn_count,
    input  logic [IW-1:0]                       cfg_axi_id,       // FIXED-mode id / start seed for COUNTER+LFSR modes
    // AR ID generation mode:
    //   0 = FIXED:   every AR uses cfg_axi_id verbatim
    //   1 = COUNTER: 8-bit counter starting at 8'(cfg_axi_id), +1 per AR
    //   2 = LFSR:    8-bit Fibonacci LFSR seeded from 8'(cfg_axi_id)|1
    input  logic [1:0]                          cfg_id_mode,
    input  logic [2:0]                          cfg_axi_size,
    input  logic [1:0]                          cfg_axi_burst,

    input  logic [LFSR_WIDTH-1:0]               cfg_lfsr_seed,    // 0 → use param

    // Rowhammer / aggressor-pair mode: when 1, the index fed to
    // dma_address_gen is the LSB of the transaction counter, so AR/R
    // addresses alternate base, base+stride_0 per transaction. stride_0
    // is reused as the aggressor-pair offset; no new stride port is
    // added. Both AR and R addr-gens see the same hammer index so the
    // two paths stay in lockstep.
    input  logic                                cfg_hammer_en,

    // Address index shaping (TASK-049; see the header). idx1_shift splits the
    // transaction index between dma_address_gen's two dimensions (0 = the
    // legacy one-dimensional walk); addr_lfsr replaces the counter with an
    // INDEX_WIDTH-bit LFSR. Both sampled at cfg_start like the rest.
    input  logic [3:0]                          cfg_idx1_shift,
    input  logic                                cfg_addr_lfsr,
    // idx1_bit = 1 (pumice TASK-060): dimension 1 is the single bit
    // idx1_shift of the index, dimension 0 the index with that bit removed
    // (see the header). Ignored in hammer mode.
    input  logic                                cfg_idx1_bit,

    // Data source select: 0 = phase-counter LFSR; 1 = address-derived
    // hash; 2 = fill_pattern replicated across the data bus. In hash
    // mode each beat's expected data is a pure function of its byte
    // address, and the address comes from the beat's burst found by RID,
    // so multi-id / OOO completion validates (BUG-043). FILL mode compares
    // against cfg_fill_pattern replicated across the bus. MUST match the
    // writer's cfg_data_mode + seeds / fill_pattern for cross-block validity.
    input  logic [1:0]                          cfg_data_mode,
    input  logic [31:0]                         cfg_fill_pattern,
    input  logic [31:0]                         cfg_hash_seed0,
    input  logic [31:0]                         cfg_hash_seed1,
    input  logic [31:0]                         cfg_hash_seed2,

    // Inter-burst idle gap (0..2^GAP_WIDTH-1 cycles between rlast on burst N
    // and the AR for burst N+1; 0..15 at the default width). Independent from
    // the writer's gap so a sweep can vary R-side pressure separately.
    input  logic [GAP_WIDTH-1:0]                cfg_rd_gap,
    // gap_sweep = 1 (pumice TASK-060): the gap after burst n is cfg_rd_gap +
    // (n mod 8), saturating at the port width (see the header).
    input  logic                                cfg_gap_sweep,

    // ---- Runtime cap on bursts in flight ----
    // MAX_OUTSTANDING is the hardware ceiling (queues and counters are built
    // for it); this dials the ACTIVE limit down without a rebuild, which is
    // what a bandwidth-vs-outstanding sweep needs -- one bitstream walks the
    // whole curve instead of one bitstream per point.
    //
    // 0 means "use MAX_OUTSTANDING", so an instance that ties this off behaves
    // exactly as it did before the port existed. Values above MAX_OUTSTANDING
    // clamp to it rather than wrapping: the counters are sized for the
    // parameter, and a host that writes 40 into a 32-deep engine should get 32
    // and a curve that flattens, not a silent wrap to 8.
    input  logic [OSW-1:0]                      cfg_max_outstanding,

    input  logic                                cfg_start,
    output logic                                cfg_done,

    // ==========================================================================
    // Telemetry
    // ==========================================================================
    output logic [CRC_WIDTH-1:0]                o_actual_crc,
    output logic                                o_actual_crc_valid,  // high with cfg_done (LFSR mode, every beat in order)
    output logic                                o_data_error,        // sticky on R beat mismatch
    output logic                                o_rresp_error,       // sticky on non-OKAY R beat
    output logic [TXN_COUNT_WIDTH-1:0]          o_beats_mismatched,  // count of mismatching R beats
    output logic [31:0]                         o_err_bits,          // accumulated popcount of mismatch bits
    // 1:1 accounting: TOO MANY beats is as much an error as too few. A stray /
    // late / duplicate R beat arriving while the engine is not consuming
    // (IDLE / DONE / GAP, or RUN with no burst outstanding) is DRAINED here
    // (so it cannot sit on the bus and poison the NEXT run's compare as its
    // first beat) and latched as a sticky error + count.
    output logic                                o_stray_beat_error,  // sticky
    output logic [TXN_COUNT_WIDTH-1:0]          o_stray_beats,       // count

    // ==========================================================================
    // M-side AXI4 (out to fabric)
    // ==========================================================================
    output logic [IW-1:0]              m_axi_arid,
    output logic [AW-1:0]              m_axi_araddr,
    output logic [7:0]                 m_axi_arlen,
    output logic [2:0]                 m_axi_arsize,
    output logic [1:0]                 m_axi_arburst,
    output logic                       m_axi_arlock,
    output logic [3:0]                 m_axi_arcache,
    output logic [2:0]                 m_axi_arprot,
    output logic [3:0]                 m_axi_arqos,
    output logic [3:0]                 m_axi_arregion,
    output logic [UW-1:0]              m_axi_aruser,
    output logic                       m_axi_arvalid,
    input  logic                       m_axi_arready,

    input  logic [IW-1:0]              m_axi_rid,
    input  logic [DW-1:0]              m_axi_rdata,
    input  logic [1:0]                 m_axi_rresp,
    input  logic                       m_axi_rlast,
    input  logic [UW-1:0]              m_axi_ruser,
    input  logic                       m_axi_rvalid,
    output logic                       m_axi_rready,

    // ==========================================================================
    // Debug observability — drained by the bench when DBG_FIFO_DEPTH > 0.
    // Each pop yields one (actual, expected, mismatch) record captured
    // at the corresponding R beat handshake. Tied off when depth == 0.
    // ==========================================================================
    output logic                       dbg_valid,
    input  logic                       dbg_ready,
    output logic [DW-1:0]              dbg_actual,
    output logic [DW-1:0]              dbg_expected,
    output logic                       dbg_mismatch
);

    //==========================================================================
    // Active outstanding limit
    //==========================================================================
    // Resolve the runtime dial against the built ceiling once, here, so every
    // use downstream reads one signal and cannot disagree about the policy.
    // Zero means "as built"; anything above the ceiling saturates at it.
    logic [OSW-1:0] w_os_limit;
    assign w_os_limit = (cfg_max_outstanding == '0)                    ? OSW'(MAX_OUTSTANDING)
                      : (cfg_max_outstanding > OSW'(MAX_OUTSTANDING))  ? OSW'(MAX_OUTSTANDING)
                                                                       : cfg_max_outstanding;

    //==========================================================================
    // Config guard — the AxLEN==integer-multiple-of-DRAM-burst requirement (read
    // side). On each cfg_start, verify cfg_burst_len is a nonzero multiple of
    // BURST_LEN_MULTIPLE (AXI beats per DRAM burst). A non-conforming value SLVERRs
    // / partial-reads at the intake and the CRC read-back mismatches. Sim-only
    // ($error); the host must validate before programming BLEN_TXN on silicon.
    // Skipped when BURST_LEN_MULTIPLE==1 (unconstrained). Mirror of the write gen.
    //==========================================================================
`ifndef SYNTHESIS
    always_ff @(posedge aclk) begin
        if (aresetn && cfg_start && (BURST_LEN_MULTIPLE > 1)) begin
            assert (cfg_burst_len != 8'd0)
                else $error("axi4_master_rd_crc_check: cfg_burst_len=0 illegal");
            assert ((32'(cfg_burst_len) % BURST_LEN_MULTIPLE) == 0)
                else $error("axi4_master_rd_crc_check: cfg_burst_len=%0d not a multiple of BURST_LEN_MULTIPLE=%0d (AXI beats per DRAM burst) -> ragged burst -> SLVERR/partial read",
                            cfg_burst_len, BURST_LEN_MULTIPLE);
        end
    end
`endif

    //==========================================================================
    // FSM — fully decoupled AR and R (the R side matches by RID). arvalid
    // never drops from first assertion to last AR handshake at gap=0.
    //==========================================================================
    typedef enum logic [1:0] {
        S_IDLE = 2'd0,
        S_RUN  = 2'd1,   // AR + R paths active
        S_GAP  = 2'd2,
        S_DONE = 2'd3
    } state_e;

    state_e                       r_state;

    // Latched workload program
    logic [AW-1:0]                r_base_addr;
    logic signed [STRIDE_WIDTH-1:0] r_stride_0, r_stride_1;
    logic [AW-1:0]                r_wrap_0, r_wrap_1;
    logic [7:0]                   r_burst_len;
    logic [GAP_WIDTH-1:0]         r_rd_gap;
    logic [TXN_COUNT_WIDTH-1:0]   r_txn_count;
    logic [IW-1:0]                r_axi_id;
    logic [2:0]                   r_axi_size;
    logic [1:0]                   r_axi_burst;
    logic [LFSR_WIDTH-1:0]        r_lfsr_seed_eff;
    logic                         r_hammer_en;       // rowhammer address mode
    logic [3:0]                   r_idx1_shift;      // TASK-049 index split (0 = legacy)
    logic                         r_addr_lfsr;       // TASK-049 LFSR index source
    logic                         r_idx1_bit;        // TASK-060 one-bit split
    logic                         r_gap_sweep;       // TASK-060 gap walks 0..7 above the base
    logic [2:0]                   r_gap_phase;       // bursts done mod 8 (the sweep index)
    logic [1:0]                   r_data_mode;       // 0=LFSR, 1=ADDR_HASH, 2=FILL
    logic [31:0]                  r_fill_pattern;
    logic [31:0]                  r_hash_seed0;
    logic [31:0]                  r_hash_seed1;
    logic [31:0]                  r_hash_seed2;
    logic [1:0]                   r_id_mode;
    logic [7:0]                   r_id_counter;

    // Progress counters — AR and R paths advance independently.
    logic [TXN_COUNT_WIDTH-1:0]   r_ar_req_count;     // AR addr-gen req handshakes
    logic [TXN_COUNT_WIDTH-1:0]   r_ar_issued;        // AR handshakes
    logic [TXN_COUNT_WIDTH-1:0]   r_bursts_done;      // rlast handshakes
    logic [GAP_WIDTH-1:0]         r_gap_left;

    //==========================================================================
    // dma_address_gen -- the AR path's addresses. Until 2026-12-06 a second
    // instance walked the same descriptor for the R side and was popped at
    // each RLAST, which tied every R burst to the AR of the same ORDINAL:
    // correct only for in-order returns (rtl/amba BUG-043). The R side now
    // takes each burst's address from the outstanding-AR table below,
    // matched by RID.
    //
    // In hammer mode the index is the LSB of the transaction counter so
    // addresses alternate base / base+stride_0 per transaction.
    //
    // The index below is shaped combinationally (LFSR / counter mux, the
    // idx1_shift split, the lo mask) and the generator's first stage is a
    // DSP multiply plus the wrap mask. In one clock that was 6 LUT levels +
    // an unregistered DSP48, 10.5 ns on the Nexys A7 harness at 100 MHz, the
    // single largest failing class on the board (2026-10-28). INPUT_REG puts a
    // flop between the two; the address arrives one cycle later, which the
    // valid/ready plumbing absorbs.
    //==========================================================================
    logic [INDEX_WIDTH-1:0]       w_ar_addr_index;
    logic [INDEX_WIDTH-1:0]       w_ar_addr_index_1;
    // assigned with the index shaping below (TASK-049), after the LFSRs

    logic                         w_ar_addr_req_valid;
    logic                         w_ar_addr_req_ready;
    logic                         w_ar_addr_result_valid;
    logic                         w_ar_addr_result_ready;
    logic [AW-1:0]                w_ar_addr_result;

    dma_address_gen #(
        .ADDR_WIDTH  (AW),
        .INDEX_WIDTH (INDEX_WIDTH),
        .STRIDE_WIDTH(STRIDE_WIDTH),
        .TAG_WIDTH   (8),
        .INPUT_REG   (1'b1)
    ) u_addr_gen_ar (
        .i_clk             (aclk),
        .i_rst_n           (aresetn),

        .i_cfg_base_addr   (r_base_addr),
        .i_cfg_stride_0    (r_stride_0),
        .i_cfg_stride_1    (r_stride_1),
        .i_cfg_wrap_mask_0 (r_wrap_0),
        .i_cfg_wrap_mask_1 (r_wrap_1),

        .i_req_valid       (w_ar_addr_req_valid),
        .o_req_ready       (w_ar_addr_req_ready),
        .i_req_index_0     (w_ar_addr_index),
        .i_req_index_1     (w_ar_addr_index_1),
        .i_req_tag         (8'd0),

        .o_result_valid    (w_ar_addr_result_valid),
        .i_result_ready    (w_ar_addr_result_ready),
        .o_result_addr     (w_ar_addr_result),
        .o_result_tag      ()
    );


    //==========================================================================
    // LFSR — advances on every accepted R beat. Same logic as writer side
    // so the two LFSR streams stay phase-aligned: same total beat count
    // ⇒ same word ⇒ bit-for-bit match.
    //==========================================================================
    logic                         w_r_beat;       // accepted R beat at FUB side
    logic                         w_r_consuming, w_stray_beat;
    logic                         w_r_take;       // accepted beat of an open burst (not a stray)
    logic                         w_r_free;       // ... its last
    logic                         w_lfsr_load;
    logic [LFSR_WIDTH-1:0]        w_lfsr_out;

    // Same combinational seed mux as axi4_master_wr_injector.
    logic [LFSR_WIDTH-1:0] w_lfsr_seed_data;
    assign w_lfsr_seed_data = w_lfsr_load
                            ? ((cfg_lfsr_seed == '0) ? LFSR_SEED
                                                     : cfg_lfsr_seed)
                            : r_lfsr_seed_eff;

    shifter_lfsr_fibonacci #(
        .WIDTH          (LFSR_WIDTH),
        .TAP_INDEX_WIDTH(12),
        .TAP_COUNT      (4)
    ) u_lfsr (
        .clk      (aclk),
        .rst_n    (aresetn),
        .enable   (w_r_take || w_lfsr_load),   // owned beats only: a drained stray never steps it
        .seed_load(w_lfsr_load),
        .seed_data(w_lfsr_seed_data),
        .taps     (LFSR_TAPS),
        .lfsr_out (w_lfsr_out),
        .lfsr_done()
    );

    //==========================================================================
    // Address index shaping (TASK-049). Two INDEX_WIDTH-bit LFSRs, one per
    // address path, seeded together at cfg_start from the same seed as the
    // data LFSR (forced odd so it is never the all-zero lock-up state) and
    // stepped on their own path's request accept -- the k-th AR/R request
    // therefore reads the k-th value on both paths. The index then splits:
    // low idx1_shift bits to dimension 0, the rest to dimension 1.
    //==========================================================================
    logic [INDEX_WIDTH-1:0] w_ar_idx_lfsr, w_idx_seed;
    logic [INDEX_WIDTH-1:0] w_ar_idx_raw,  w_idx_lo_mask;
    assign w_idx_seed = INDEX_WIDTH'(w_lfsr_seed_data) | INDEX_WIDTH'(1);

    shifter_lfsr_fibonacci #(
        .WIDTH          (INDEX_WIDTH),
        .TAP_INDEX_WIDTH(12),
        .TAP_COUNT      (4)
    ) u_idx_lfsr_ar (
        .clk      (aclk),
        .rst_n    (aresetn),
        .enable   ((w_ar_addr_req_valid && w_ar_addr_req_ready) || w_lfsr_load),
        .seed_load(w_lfsr_load),
        .seed_data(w_idx_seed),
        .taps     (ADDR_LFSR_TAPS),
        .lfsr_out (w_ar_idx_lfsr),
        .lfsr_done()
    );


    assign w_ar_idx_raw  = r_addr_lfsr ? w_ar_idx_lfsr : INDEX_WIDTH'(r_ar_req_count);
    assign w_idx_lo_mask  = (r_idx1_shift == 4'd0) ? {INDEX_WIDTH{1'b1}}
                          : ((INDEX_WIDTH'(1) << r_idx1_shift) - INDEX_WIDTH'(1));
    // hammer mode keeps its legacy meaning: index_0 = counter LSB, index_1 = 0
    // one-bit split (TASK-060): dimension 1 = bit k, dimension 0 = the index
    // with bit k squeezed out (low k bits kept, the rest shifted down one)
    logic [INDEX_WIDTH-1:0] w_idx_bit_lo_mask, w_ar_idx_bit0, w_ar_idx_bit1;
    logic [4:0]             w_idx1_shift_p1;
    assign w_idx_bit_lo_mask = (INDEX_WIDTH'(1) << r_idx1_shift) - INDEX_WIDTH'(1);
    assign w_idx1_shift_p1   = 5'(r_idx1_shift) + 5'd1;
    assign w_ar_idx_bit0 = (w_ar_idx_raw & w_idx_bit_lo_mask) | ((w_ar_idx_raw >> w_idx1_shift_p1) << r_idx1_shift);
    assign w_ar_idx_bit1 = (w_ar_idx_raw >> r_idx1_shift) & INDEX_WIDTH'(1);
    assign w_ar_addr_index   = r_hammer_en ? INDEX_WIDTH'(r_ar_req_count[0])
                             : r_idx1_bit  ? w_ar_idx_bit0 : (w_ar_idx_raw & w_idx_lo_mask);
    assign w_ar_addr_index_1 = r_hammer_en ? INDEX_WIDTH'(0)
                             : r_idx1_bit  ? w_ar_idx_bit1
                             : (r_idx1_shift == 4'd0) ? INDEX_WIDTH'(0) : (w_ar_idx_raw >> r_idx1_shift);

    // gap after the burst now finishing: the base, or base + phase in a sweep,
    // saturating at the port width
    localparam int GSW = GAP_WIDTH + 1;
    logic [GSW-1:0]       w_gap_sum;
    logic [GAP_WIDTH-1:0] w_gap_now;
    assign w_gap_sum = GSW'(r_rd_gap) + GSW'(r_gap_phase);
    assign w_gap_now = !r_gap_sweep ? r_rd_gap
                     : (w_gap_sum[GSW-1] ? {GAP_WIDTH{1'b1}} : w_gap_sum[GAP_WIDTH-1:0]);

    //==========================================================================
    // FUB-side AXI handshakes — driven from FSM
    //==========================================================================
    logic                         fub_arvalid;
    logic                         fub_arready;
    logic                         fub_rvalid;
    logic                         fub_rready;
    logic                         fub_rlast;
    logic [DW-1:0]                fub_rdata;
    logic [1:0]                   fub_rresp;

    //==========================================================================
    // AR ID generator — mirrors the writer's AW ID logic.
    //==========================================================================
    logic [7:0]  w_id_lfsr_out;
    logic        w_id_lfsr_advance;

    assign w_id_lfsr_advance = fub_arvalid && fub_arready;

    shifter_lfsr_fibonacci #(
        .WIDTH          (8),
        .TAP_INDEX_WIDTH(4),
        .TAP_COUNT      (4)
    ) u_id_lfsr (
        .clk      (aclk),
        .rst_n    (aresetn),
        .enable   (w_id_lfsr_advance || w_lfsr_load),
        .seed_load(w_lfsr_load),
        .seed_data(8'(cfg_axi_id) | 8'h01),
        .taps     ({4'd7, 4'd6, 4'd5, 4'd1}),
        .lfsr_out (w_id_lfsr_out),
        .lfsr_done()
    );

    logic [IW-1:0] w_ar_id_out;
    always_comb begin
        unique case (r_id_mode)
            2'd0:    w_ar_id_out = r_axi_id;
            2'd1:    w_ar_id_out = IW'(r_id_counter);
            2'd2:    w_ar_id_out = IW'(w_id_lfsr_out);
            default: w_ar_id_out = r_axi_id;
        endcase
    end

    assign w_r_beat = fub_rvalid && fub_rready;

    // ---- AR path ----
    assign w_ar_addr_req_valid = (r_state == S_RUN)
                              && (r_ar_req_count < r_txn_count);
    assign fub_arvalid         = (r_state == S_RUN)
                              && (r_ar_issued < r_txn_count)
                              && ((r_ar_issued - r_bursts_done) < TXN_COUNT_WIDTH'(w_os_limit))
                              && w_ar_addr_result_valid;
    assign w_ar_addr_result_ready = fub_arvalid && fub_arready;

    // ---- R path: the outstanding-AR table (rtl/amba BUG-043) ----
    //
    // AXI4 orders R only within one ID. Bursts on different IDs may come
    // back in any order and interleave beat by beat, so an R beat is tied to
    // its AR by RID, never by arrival position. Each AR handshake writes one
    // entry (the slot count is MAX_OUTSTANDING, the same ceiling the AR side
    // already enforces, so a free slot always exists when an AR can issue):
    //
    //   flops, one per slot (compared in parallel):
    //     r_t_vld   the slot holds an outstanding burst
    //     r_t_id    its ARID (the low RID_MATCH_WIDTH bits, those RID returns)
    //     r_t_beat  beats of it taken so far (its own beat state, since
    //               bursts on different IDs interleave)
    //     r_t_wait  an older burst on the same ID is still open
    //     r_t_pred  that older burst's slot
    //     r_t_succ  a younger burst on the same ID waits on this one
    //   distributed RAM, one word per slot, written at the AR, read by the
    //   compare pipeline:
    //     the burst's first-beat byte address and its AR ordinal (mod 2^SW)
    //
    // Same-ID order: an AR whose ID matches an open slot with no successor
    // (that ID's youngest) is chained behind it (wait, pred) and the tail
    // gets succ. At that tail's RLAST every slot waiting on it is released.
    // A beat looks up the one slot with r_t_vld && !r_t_wait && id == RID:
    // per ID only the oldest open burst is eligible, which is exactly AXI's
    // same-ID rule, so the match is unique.
    //
    // A beat that matches no slot is a STRAY (see below): over-delivery, a
    // late beat from a previous run, or a beat with an ID this reader never
    // issued or has already completed. It is drained and counted, never
    // compared.
    localparam int NE = MAX_OUTSTANDING;
    localparam int EW = (NE > 1) ? $clog2(NE) : 1;
    localparam int SW = $clog2(NE) + 1;        // AR ordinal mod 2^SW: > NE apart never coexist
    localparam int MW = (RID_MATCH_WIDTH < 1) ? 1
                      : (RID_MATCH_WIDTH > AXI_ID_WIDTH) ? AXI_ID_WIDTH : RID_MATCH_WIDTH;

    logic [IW-1:0]   fub_rid;
    logic [NE-1:0]   r_t_vld, r_t_wait, r_t_succ;
    logic [MW-1:0]   r_t_id   [NE];    // the ARID bits that return on RID
    logic [7:0]      r_t_beat [NE];
    logic [EW-1:0]   r_t_pred [NE];
    // per-slot burst base and AR ordinal: written at the AR, read one
    // cycle after the beat by the compare pipeline
    (* ram_style = "distributed" *)
    /* synthesis ramstyle = "MLAB" */
    logic [AW+SW-1:0] r_t_ram [NE];

    // lookup at the beat
    logic [NE-1:0] w_r_match;
    logic          w_r_hit;
    logic [EW-1:0] w_r_slot;
    logic [7:0]    w_r_beatcnt;
    always_comb begin
        w_r_slot    = '0;
        w_r_beatcnt = '0;
        for (int e = 0; e < NE; e++) begin
            w_r_match[e] = r_t_vld[e] && !r_t_wait[e] && (r_t_id[e] == fub_rid[MW-1:0]);
            if (w_r_match[e]) begin
                w_r_slot    = w_r_slot    | EW'(e);
                w_r_beatcnt = w_r_beatcnt | r_t_beat[e];
            end
        end
        w_r_hit = |w_r_match;
    end

    // allocation at the AR
    logic          w_ar_hs;
    logic [NE-1:0] w_ar_tailv;
    logic          w_ar_tail_hit, w_ar_tail_freeing, w_ar_chain;
    logic [EW-1:0] w_ar_tail, w_free_slot;
    assign w_ar_hs = fub_arvalid && fub_arready;
    always_comb begin
        w_ar_tail   = '0;
        w_free_slot = '0;
        for (int e = 0; e < NE; e++) begin
            w_ar_tailv[e] = r_t_vld[e] && !r_t_succ[e] && (r_t_id[e] == w_ar_id_out[MW-1:0]);
            if (w_ar_tailv[e]) w_ar_tail = w_ar_tail | EW'(e);
        end
        for (int e = NE - 1; e >= 0; e--)
            if (!r_t_vld[e]) w_free_slot = EW'(e);
        w_ar_tail_hit = |w_ar_tailv;
    end

    // Ready to absorb an R beat when it matches an open burst and the
    // engine is running (in S_GAP a matching beat waits on the bus).
    assign w_r_consuming = (r_state == S_RUN) && w_r_hit;
    // A STRAY is an R beat no open burst owns (over-delivery, a late return
    // from a previous run, an ID this reader is not waiting on): DRAIN it
    // (rready high) and flag it, instead of leaving it parked on the bus to
    // desync the next run's compare. A beat for an open burst that we are
    // merely not ready to consume yet (S_GAP) is NOT a stray: it waits.
    // Detect on the FUB side of the internal read skid, not the m_axi pins:
    // the skid has no same-cycle fall-through, so a pin-side detect accepted
    // the stray INTO the skid and then dropped rready -- the beat parked at
    // the skid head and poisoned the next run's first compare (the exact
    // failure this drain exists to prevent). fub_rvalid sees the parked beat
    // until it is genuinely popped.
    assign w_stray_beat  = fub_rvalid && !w_r_hit;
    assign fub_rready    = w_r_consuming || w_stray_beat;
    assign w_r_take      = fub_rvalid && w_r_consuming;     // a beat of an open burst
    assign w_r_free      = w_r_take && fub_rlast;           // ... its last
    // the tail this AR would chain behind closes in this very cycle
    assign w_ar_tail_freeing = w_r_free && (w_r_slot == w_ar_tail);
    assign w_ar_chain        = w_ar_tail_hit && !w_ar_tail_freeing;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_t_vld  <= '0;
            r_t_wait <= '0;
            r_t_succ <= '0;
        end else if (w_lfsr_load) begin
            // a new run starts with no burst open
            r_t_vld  <= '0;
            r_t_wait <= '0;
            r_t_succ <= '0;
        end else begin
            if (w_r_free) begin
                r_t_vld[w_r_slot]  <= 1'b0;
                r_t_succ[w_r_slot] <= 1'b0;
                for (int e = 0; e < NE; e++)
                    if (r_t_wait[e] && (r_t_pred[e] == w_r_slot)) r_t_wait[e] <= 1'b0;
            end
            if (w_ar_hs) begin
                // w_free_slot is not valid, so never the slot freed above
                r_t_vld[w_free_slot]  <= 1'b1;
                r_t_succ[w_free_slot] <= 1'b0;
                r_t_wait[w_free_slot] <= w_ar_chain;
                if (w_ar_chain) r_t_succ[w_ar_tail] <= 1'b1;
            end
        end
    )

    // slot data (no reset: qualified by r_t_vld)
    always_ff @(posedge aclk) begin
        if (w_r_take)
            r_t_beat[w_r_slot] <= w_r_beatcnt + 8'd1;
        if (w_ar_hs) begin
            r_t_id[w_free_slot]   <= w_ar_id_out[MW-1:0];
            r_t_beat[w_free_slot] <= 8'd0;
            r_t_pred[w_free_slot] <= w_ar_tail;
            r_t_ram[w_free_slot]  <= {SW'(r_ar_issued), w_ar_addr_result};
        end
    end

    //==========================================================================
    // Expected pattern data — three sources, muxed by r_data_mode:
    //   mode 0: 32-bit Fibonacci LFSR replicated across DW (phase-counter)
    //   mode 1: 32-bit Murmur3-fmix-style address hash, per-32-bit slice
    //   mode 2: cfg_fill_pattern replicated across DW
    //==========================================================================
    localparam int REPLICATION_FACTOR = (DW + 31) / 32;
    logic [REPLICATION_FACTOR*32-1:0] w_expected_replicated;   // assigned after the compare stages

    logic [REPLICATION_FACTOR*32-1:0] w_fill_replicated;
    assign w_fill_replicated = {REPLICATION_FACTOR{r_fill_pattern}};

    //-------------------------------------------------------------------------
    // Compare pipeline (rtl/amba BUG-043)
    //-------------------------------------------------------------------------
    // Stage 1 (the beat): the table lookup above picks the slot and its beat
    // count; the beat's data and the LFSR word are registered with them.
    // Stage 2: the slot's RAM word gives the burst base and AR ordinal; the
    // byte address base + (beat << size) is registered. Stage 3: the address
    // hash and the compare, from registers only.
    //
    // The adder in front of the hash was once the harness's worst path
    // (granite at 100 MHz, 2026-10-28: beat counter -> adder -> hash ->
    // 64-bit compare, 18 levels); it ends at a register here, and the CAM
    // lookup ends at stage 1's registers, so the hash-and-compare stage sees
    // exactly the depth it saw before. The compare result lands two cycles
    // after the beat; cfg_done waits for it (DONE_SETTLE below).
    //
    // In order: the beat belongs to the oldest open burst (its AR ordinal ==
    // bursts done at the beat). LFSR mode (0) is an arrival-order contract,
    // valid only while every beat is in order; one out-of-order beat clears
    // o_actual_crc_valid for the run (see the header).
    logic                    r_p2_vld;
    logic [EW-1:0]           r_p2_slot;
    logic [7:0]              r_p2_beat;
    logic [DW-1:0]           r_p2_data;
    logic [LFSR_WIDTH-1:0]   r_p2_lfsr;
    logic [SW-1:0]           r_p2_bdone;
    logic                    r_p3_vld;
    logic [AW-1:0]           r_p3_addr;
    logic [DW-1:0]           r_p3_data;
    logic [LFSR_WIDTH-1:0]   r_p3_lfsr;
    logic                    r_reordered;    // sticky over the run
    logic                    r_crc_valid;    // the run ended in LFSR mode

    logic [AW-1:0]           w_p2_base;
    logic [SW-1:0]           w_p2_seq;
    assign {w_p2_seq, w_p2_base} = r_t_ram[r_p2_slot];
    logic w_p2_ooo;
    assign w_p2_ooo = r_p2_vld && (w_p2_seq != r_p2_bdone);

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_p2_vld    <= 1'b0;
            r_p3_vld    <= 1'b0;
            r_reordered <= 1'b0;
        end else begin
            r_p2_vld    <= w_r_take && !w_lfsr_load;
            // an accepted start flushes the pipeline too: the previous
            // run's last beat must not be scored against the new run's
            // configuration on a re-arm straight from S_DONE
            r_p3_vld    <= r_p2_vld && !w_lfsr_load;
            if (w_lfsr_load)   r_reordered <= 1'b0;
            else if (w_p2_ooo) r_reordered <= 1'b1;
        end
    )
    always_ff @(posedge aclk) begin
        if (w_r_take) begin
            r_p2_slot  <= w_r_slot;
            r_p2_beat  <= w_r_beatcnt;
            r_p2_data  <= fub_rdata;
            r_p2_lfsr  <= w_lfsr_out;
            r_p2_bdone <= SW'(r_bursts_done);
        end
        if (r_p2_vld) begin
            r_p3_addr <= w_p2_base + (AW'(r_p2_beat) << r_axi_size);
            r_p3_data <= r_p2_data;
            r_p3_lfsr <= r_p2_lfsr;
        end
    end

    logic [AW-1:0]                w_byte_addr_for_beat;
    assign w_byte_addr_for_beat = r_p3_addr;
    // mode 0: the LFSR word the beat arrived with (stage 3)
    assign w_expected_replicated = {REPLICATION_FACTOR{r_p3_lfsr}};

    //-------------------------------------------------------------------------
    // Address hash + per-beat compare, combinational
    //-------------------------------------------------------------------------
    // Must match axi4_master_wr_injector's f_addr_hash32 and the Python
    // mirror in bin/TBClasses/axi4/axi4_master_wr_injector_tb.py bit for
    // bit -- see the writer for why the function is four seeded rotate-XOR
    // rounds instead of Murmur3 fmix, and for the avalanche measurements.
    //
    // The compare used to sit at the output of a four-stage pipeline that
    // existed only to isolate two 32-bit multiplies, with the returned rdata
    // dragged through the same stages to stay aligned. Rotates are wiring, so
    // the expected value is available in the same cycle as the beat and the
    // compare happens where it belongs: on the R handshake. That deletes the
    // pipeline, its DSPs, the delayed rdata shadow, and the drain condition
    // cfg_done needed to avoid losing a trailing mismatch.
    localparam int REP = REPLICATION_FACTOR;

    // Argument is `v`, not `x`: f_addr_hash32 below declares its own local
    // `x`, and the declaration-order checker reads the file linearly -- a
    // function argument sharing a name with a later local reads as a use
    // before declaration. Cheap to avoid, and the checker is right to be
    // literal about it.
    function automatic logic [31:0] f_rotl32(input logic [31:0] v,
                                             input int unsigned k);
        return (v << k) | (v >> (32 - k));
    endfunction

    function automatic logic [31:0] f_addr_hash32(input logic [31:0] addr);
        logic [31:0] x;
        x = addr ^ r_hash_seed0;
        x = x ^ f_rotl32(x, 23);
        x = x ^ r_hash_seed1;
        x = x ^ f_rotl32(x, 21);
        x = x ^ f_rotl32(x, 17);
        x = x ^ r_hash_seed2;
        x = x ^ f_rotl32(x, 7);
        return x;
    endfunction

    // Lanes keyed on the BUS-ALIGNED beat address, as the writer places them
    // (lane s = bytes at aligned + 4s): a narrow beat's data sits in the lanes
    // its address selects, so a narrow read is checked on exactly those lanes
    // and the other lanes are ignored (their contents belong to another
    // transfer). Full-width beats start bus-aligned: unchanged for them.
    localparam int LANE_B = $clog2(DW / 8);
    logic [AW-1:0] w_beat_addr_aligned;
    assign w_beat_addr_aligned = {w_byte_addr_for_beat[AW-1:LANE_B], {LANE_B{1'b0}}};
    logic [DW-1:0] w_hash_expected;
    always_comb begin
        w_hash_expected = '0;
        for (int s = 0; s < REP; s++) begin
            w_hash_expected[s*32 +: 32] =
                f_addr_hash32(w_beat_addr_aligned[31:0] + 32'(s * 4));
        end
    end
    // byte lanes this beat covers (all for a full-width beat)
    logic [DW/8-1:0] w_lane_en;
    logic [DW-1:0]   w_lane_mask;
    always_comb begin
        if (r_axi_size >= 3'(LANE_B)) w_lane_en = {(DW/8){1'b1}};
        else begin
            automatic logic [DW/8:0] ones = ((DW/8+1)'(1) << (1 << r_axi_size)) - (DW/8+1)'(1);
            w_lane_en = (DW/8)'(ones << w_byte_addr_for_beat[LANE_B-1:0]);
        end
        for (int b = 0; b < DW/8; b++) w_lane_mask[b*8 +: 8] = {8{w_lane_en[b]}};
    end

    logic [DW-1:0] w_cp_expected;
    always_comb begin
        unique case (r_data_mode)
            2'd0:    w_cp_expected = w_expected_replicated[DW-1:0];
            2'd1:    w_cp_expected = w_hash_expected;
            2'd2:    w_cp_expected = w_fill_replicated[DW-1:0];
            default: w_cp_expected = w_expected_replicated[DW-1:0];
        endcase
    end

    // Per-beat data mismatch, in compare stage 3 (two cycles after the beat).
    logic w_cp_mismatch;
    // hash mode compares only the lanes the transfer covers; the other modes
    // (LFSR phase stream, fill pattern) are full-beat contracts as before
    assign w_cp_mismatch = r_p3_vld && ((r_data_mode == 2'd1)
                                        ? (((r_p3_data ^ w_cp_expected) & w_lane_mask) != '0)
                                        : (r_p3_data != w_cp_expected));

    //==========================================================================
    // CRC -- over the RECEIVED data (memory-controllers ISSUE-011)
    //==========================================================================
    // Until 2026-12-05 this CRC hashed w_lfsr_out, the locally regenerated
    // EXPECTED word, on every accepted beat. Its value was therefore a pure
    // function of the seed and the beat count: it equalled the writer's
    // o_expected_crc whenever the run completed, whatever came back on R.
    // Three gabbro alignment mutants put 30, 46 and 64 of 64 beats wrong and
    // the CRC still "matched"; so did unleveled gabbro silicon, 64 of 64.
    //
    // Now the CRC word is lane 0 of the received beat. In LFSR mode (the only
    // mode that reports a CRC) the writer replicates one 32-bit LFSR word
    // across every lane and hashes that word once per beat, so lane 0 of a
    // clean beat IS the writer's CRC word and a clean run still reproduces
    // o_expected_crc exactly -- no writer change, and the writer-vs-slave
    // interchange is untouched. A wrong lane-0 word changes the CRC with
    // CRC-32 strength. The other lanes are checked against lane 0 (the
    // replication contract): any beat whose lanes disagree sets r_lane_split,
    // which inverts the reported CRC, so an error confined to the upper lanes
    // cannot leave the summary intact either. Inverting the result rather
    // than feeding another word into the CRC keeps the lane-0 stream, and so
    // a clean run's value, identical to the writer's.
    logic [REPLICATION_FACTOR*32-1:0] w_rdata_pad;
    logic [REPLICATION_FACTOR*32-1:0] w_lane0_rep;
    logic [CRC_DATA_WIDTH-1:0]        w_crc_word;
    logic                             w_lane_split;
    logic                             r_lane_split;
    logic [CRC_WIDTH-1:0]             w_crc_acc;
    assign w_rdata_pad  = (REPLICATION_FACTOR*32)'(fub_rdata);
    assign w_lane0_rep  = {REPLICATION_FACTOR{w_rdata_pad[31:0]}};
    assign w_crc_word   = CRC_DATA_WIDTH'(w_rdata_pad[31:0]);
    assign w_lane_split = (fub_rdata != w_lane0_rep[DW-1:0]);

    // The writer hashes the full 32-bit LFSR word but can only put DW bits
    // of it on a narrower bus, so below 32 bits a clean read cannot rebuild
    // the writer's CRC word. No instance is that narrow; refuse to build one.
    if (DW < 32) begin : g_dw_guard
        $error("axi4_master_rd_crc_check: AXI_DATA_WIDTH=%0d < 32 -- the received-data CRC cannot match the writer's", DW);
    end

    localparam int W_CRC_CHUNKS = CRC_DATA_WIDTH / 8;

    dataint_crc #(
        .DATA_WIDTH(CRC_DATA_WIDTH),
        .CRC_WIDTH (CRC_WIDTH),
        .REFIN     (CRC_REFIN),
        .REFOUT    (CRC_REFOUT)
    ) u_crc (
        .POLY              (CRC_POLY),
        .POLY_INIT         (CRC_POLY_INIT),
        .XOROUT            (CRC_XOROUT),
        .clk               (aclk),
        .rst_n             (aresetn),
        .load_crc_start    (w_lfsr_load),
        .load_from_cascade (w_r_take),  // received lane-0 word, every beat of an open burst (strays excluded)
        .cascade_sel       ({W_CRC_CHUNKS{1'b1}}),
        .data              (w_crc_word),
        .crc               (w_crc_acc)
    );

    // Sticky over the run, cleared by an accepted start together with the
    // CRC. Lands one cycle after the beat, as the CRC register does; cfg_done
    // rises two cycles late, so a trailing split is always in the reported
    // value.
    `ALWAYS_FF_RST(aclk, aresetn, begin
        if (`RST_ASSERTED(aresetn))  r_lane_split <= 1'b0;
        else if (w_lfsr_load)        r_lane_split <= 1'b0;
        else if (w_r_take && (r_data_mode == 2'd0) && w_lane_split)
                                     r_lane_split <= 1'b1;
    end)

    assign o_actual_crc = w_crc_acc ^ {CRC_WIDTH{r_lane_split}};
    // The CRC is the writer's only while the beats came in AR order (LFSR
    // mode is arrival-indexed); a reordered run refuses it rather than
    // report a CRC that cannot match (rtl/amba BUG-043).
    assign o_actual_crc_valid = r_crc_valid && !r_reordered;

    // Per-beat bit-flip popcount, accumulated over the run and saturated
    // at all-ones. This quantifies rowhammer-induced bit flips without
    // disturbing the existing beat-level mismatch count.
    // TASK-043 (eight engines on the board): the XOR vector is registered
    // BEFORE the popcount. With eight read engines the harness sits at 85
    // percent of the xc7a100t and this cone (beat counter -> expected data ->
    // 64-bit XOR -> $countones) was the worst path at 75 MHz (-0.442 ns, 17-19
    // levels, 59 of 89 failing endpoints in the read engines). The register
    // cuts it in two; the accumulate below lands two cycles after the beat
    // instead of one, still long before cfg_done can be sampled over the bus.
    // Zero on cycles that followed no accepted beat, cleared with the run.
    logic [$bits(fub_rdata)-1:0] r_beat_xor;
    `ALWAYS_FF_RST(aclk, aresetn, begin
        if (`RST_ASSERTED(aresetn))                                     r_beat_xor <= '0;
        else if (cfg_start && ((r_state == S_IDLE) || (r_state == S_DONE)))
                                                                        r_beat_xor <= '0;
        else                                                            r_beat_xor <= r_p3_vld ? ((r_p3_data ^ w_cp_expected)
                                                                                                  & ((r_data_mode == 2'd1) ? w_lane_mask : {DW{1'b1}})) : '0;
    end)
    logic [31:0] w_beat_err_bits;
    assign w_beat_err_bits = 32'($countones(r_beat_xor));

    // Register the per-beat popcount before the accumulator. At 66.67 MHz the
    // comb cone beat-counter -> expected-data -> XOR -> $countones -> 32-bit
    // add -> saturate (26 levels, failing all 32 o_err_bits bits in all 4
    // engines) missed by up to -0.374 ns; the register leaves ~19 levels up
    // front and turns the accumulate into a register-to-register add. The
    // skid is zero on cycles that followed no accepted beat, so the
    // accumulator adds the trailing beat two cycles after its handshake (the
    // XOR stage above, then this one) --
    // still before cfg_done can be sampled over the CSR bus. Cleared on an
    // accepted cfg_start so a back-to-back run cannot inherit the previous
    // run's trailing count.
    logic [31:0] r_beat_err_bits;
    `ALWAYS_FF_RST(aclk, aresetn, begin
        if (`RST_ASSERTED(aresetn))                                     r_beat_err_bits <= '0;
        else if (cfg_start && ((r_state == S_IDLE) || (r_state == S_DONE)))
                                                                        r_beat_err_bits <= '0;
        else                                                            r_beat_err_bits <= w_beat_err_bits;
    end)

    //==========================================================================
    // Sequential FSM + counters + sticky errors
    //==========================================================================
    `ALWAYS_FF_RST(aclk, aresetn, begin
        if (`RST_ASSERTED(aresetn)) begin
            r_state            <= S_IDLE;
            r_base_addr        <= '0;
            r_stride_0         <= '0;
            r_stride_1         <= '0;
            r_wrap_0           <= '0;
            r_wrap_1           <= '0;
            r_burst_len        <= 8'd0;
            r_rd_gap           <= '0;
            r_txn_count        <= '0;
            r_axi_id           <= '0;
            r_axi_size         <= 3'd0;
            r_axi_burst        <= 2'd1;
            r_lfsr_seed_eff    <= LFSR_SEED;
            r_hammer_en        <= 1'b0;
            r_idx1_shift       <= 4'd0;
            r_addr_lfsr        <= 1'b0;
            r_idx1_bit         <= 1'b0;
            r_gap_sweep        <= 1'b0;
            r_gap_phase        <= 3'd0;
            r_data_mode        <= 2'b00;
            r_fill_pattern     <= 32'd0;
            r_hash_seed0       <= 32'd0;
            r_hash_seed1       <= 32'd0;
            r_hash_seed2       <= 32'd0;
            r_id_mode          <= 2'd0;
            r_id_counter       <= 8'd0;
            r_ar_req_count     <= '0;
            r_ar_issued        <= '0;
            r_bursts_done      <= '0;
            r_gap_left         <= '0;
            r_crc_valid <= 1'b0;
            o_data_error       <= 1'b0;
            o_rresp_error      <= 1'b0;
            o_beats_mismatched <= '0;
            o_err_bits         <= '0;
            o_stray_beat_error <= 1'b0;
            o_stray_beats      <= '0;
        end else begin
            // stray-beat drain accounting (any state; cfg_start clears)
            if (w_stray_beat && fub_rvalid && fub_rready) begin
                o_stray_beat_error <= 1'b1;
                o_stray_beats      <= o_stray_beats + 1'b1;
            end
            unique case (r_state)
                S_IDLE: begin
                    if (cfg_start) begin
                        r_base_addr     <= cfg_start_addr;
                        r_stride_0      <= cfg_addr_stride_0;
                        r_stride_1      <= cfg_addr_stride_1;
                        r_wrap_0        <= cfg_addr_wrap_mask_0;
                        r_wrap_1        <= cfg_addr_wrap_mask_1;
                        r_burst_len     <= (cfg_burst_len == 8'd0) ? 8'd1 : cfg_burst_len;
                        r_txn_count     <= cfg_txn_count;
                        r_axi_id        <= cfg_axi_id;
                        r_axi_size      <= cfg_axi_size;
                        r_axi_burst     <= cfg_axi_burst;
                        r_lfsr_seed_eff <= (cfg_lfsr_seed == '0) ? LFSR_SEED : cfg_lfsr_seed;
                        r_hammer_en     <= cfg_hammer_en;
                        r_idx1_shift    <= cfg_idx1_shift;
                        r_addr_lfsr     <= cfg_addr_lfsr;
                        r_idx1_bit      <= cfg_idx1_bit;
                        r_gap_sweep     <= cfg_gap_sweep;
                        r_gap_phase     <= 3'd0;
                        r_data_mode     <= cfg_data_mode;
                        r_fill_pattern  <= cfg_fill_pattern;
                        r_hash_seed0    <= cfg_hash_seed0;
                        r_hash_seed1    <= cfg_hash_seed1;
                        r_hash_seed2    <= cfg_hash_seed2;
                        r_id_mode       <= cfg_id_mode;
                        r_id_counter    <= 8'(cfg_axi_id);
                        r_rd_gap        <= cfg_rd_gap;
                        r_ar_req_count   <= '0;
                        r_ar_issued      <= '0;
                        r_bursts_done    <= '0;
                        r_gap_left       <= '0;
                        r_crc_valid <= 1'b0;
                        o_data_error       <= 1'b0;
                        o_rresp_error      <= 1'b0;
                        o_beats_mismatched <= '0;
                        o_err_bits         <= '0;
                        o_stray_beat_error <= 1'b0;
                        o_stray_beats      <= '0;
                        r_state         <= (cfg_txn_count == '0) ? S_DONE : S_RUN;
                    end
                end

                S_RUN: begin
                    // AR addr-gen req
                    if (w_ar_addr_req_valid && w_ar_addr_req_ready) begin
                        r_ar_req_count <= r_ar_req_count + 1'b1;
                    end
                    // AR handshake
                    if (fub_arvalid && fub_arready) begin
                        r_ar_issued  <= r_ar_issued + 1'b1;
                        r_id_counter <= r_id_counter + 8'd1;
                    end
                    // R beat of an open burst (a stray never counts as one)
                    if (w_r_take) begin
                        if (fub_rlast) begin
                            r_bursts_done    <= r_bursts_done + 1'b1;
                            r_gap_phase      <= r_gap_phase + 3'd1;
                            if (r_bursts_done + 1'b1 == r_txn_count) begin
                                r_state            <= S_DONE;
                                r_crc_valid <= (r_data_mode == 2'd0);
                            end else if (w_gap_now != '0) begin
                                r_state    <= S_GAP;
                                r_gap_left <= w_gap_now;
                            end
                        end
                    end
                end

                S_GAP: begin
                    if (r_gap_left == GAP_WIDTH'(1)) begin
                        r_state    <= S_RUN;
                        r_gap_left <= '0;
                    end else begin
                        r_gap_left <= r_gap_left - GAP_WIDTH'(1);
                    end
                end

                S_DONE: begin
                    if (cfg_start) begin
                        // Direct re-arm — same path as the writer block.
                        r_base_addr     <= cfg_start_addr;
                        r_stride_0      <= cfg_addr_stride_0;
                        r_stride_1      <= cfg_addr_stride_1;
                        r_wrap_0        <= cfg_addr_wrap_mask_0;
                        r_wrap_1        <= cfg_addr_wrap_mask_1;
                        r_burst_len     <= (cfg_burst_len == 8'd0) ? 8'd1 : cfg_burst_len;
                        r_txn_count     <= cfg_txn_count;
                        r_axi_id        <= cfg_axi_id;
                        r_axi_size      <= cfg_axi_size;
                        r_axi_burst     <= cfg_axi_burst;
                        r_lfsr_seed_eff <= (cfg_lfsr_seed == '0) ? LFSR_SEED : cfg_lfsr_seed;
                        r_hammer_en     <= cfg_hammer_en;
                        r_idx1_shift    <= cfg_idx1_shift;
                        r_addr_lfsr     <= cfg_addr_lfsr;
                        r_idx1_bit      <= cfg_idx1_bit;
                        r_gap_sweep     <= cfg_gap_sweep;
                        r_gap_phase     <= 3'd0;
                        r_data_mode     <= cfg_data_mode;
                        r_fill_pattern  <= cfg_fill_pattern;
                        r_hash_seed0    <= cfg_hash_seed0;
                        r_hash_seed1    <= cfg_hash_seed1;
                        r_hash_seed2    <= cfg_hash_seed2;
                        r_id_mode       <= cfg_id_mode;
                        r_id_counter    <= 8'(cfg_axi_id);
                        r_rd_gap        <= cfg_rd_gap;
                        r_ar_req_count   <= '0;
                        r_ar_issued      <= '0;
                        r_bursts_done    <= '0;
                        r_gap_left       <= '0;
                        r_crc_valid <= 1'b0;
                        o_data_error       <= 1'b0;
                        o_rresp_error      <= 1'b0;
                        o_beats_mismatched <= '0;
                        o_err_bits         <= '0;
                        // the stray pair too, as in S_IDLE (until 2026-12-05
                        // a re-arm kept them, so one stray stuck to every
                        // later run -- memory-controllers ISSUE-013)
                        o_stray_beat_error <= 1'b0;
                        o_stray_beats      <= '0;
                        r_state            <= (cfg_txn_count == '0) ? S_DONE : S_RUN;
                    end
                end

                default: r_state <= S_IDLE;
            endcase

            // Per-beat data mismatch and rresp are both checked at the R beat.
            // These run-scoped accumulators sit AFTER the case, so on the
            // cycle an accepted cfg_start clears them (w_lfsr_load: a start
            // taken in S_IDLE / S_DONE) they must stand aside, or their
            // last-assignment-wins update replaces the clear. Until 2026-12-05
            // o_err_bits did exactly that -- its accumulate was unconditional,
            // so RD_GENn_ERR_BITS never cleared on a restart and only grew run
            // over run (memory-controllers ISSUE-011).
            if (!w_lfsr_load) begin
                if (w_cp_mismatch) begin
                    o_data_error       <= 1'b1;
                    o_beats_mismatched <= o_beats_mismatched + 1'b1;
                end
                // Accumulate the REGISTERED per-beat popcount (see
                // r_beat_err_bits above): the trailing beat lands two cycles
                // after its handshake, 0 on every other cycle.
                begin
                    logic [32:0] w_err_sum;
                    w_err_sum = {1'b0, o_err_bits} + {1'b0, r_beat_err_bits};
                    o_err_bits <= w_err_sum[32] ? '1 : w_err_sum[31:0];
                end
                if (w_r_beat && fub_rresp != 2'b00) begin
                    o_rresp_error <= 1'b1;
                end
            end
        end
    end)

    assign w_lfsr_load = cfg_start && ((r_state == S_IDLE) || (r_state == S_DONE));

    // The compare is combinational at the R beat and the popcount accumulate
    // follows one cycle later on the registered operand; a trailing beat's
    // mismatch is still accumulated before cfg_done can be sampled, so it
    // needs no drain. o_actual_crc
    // does: dataint_crc registers its accumulator, so the final beat's word
    // lands one cycle AFTER the beat that completed the run. The old four-stage
    // compare pipeline hid that by holding done off for five cycles; with the
    // pipeline gone, done has to wait the one cycle explicitly or the bench
    // reads a CRC that is one word short.
    // The delay must be a GATE on the live condition, not a replacement for
    // it. A purely registered cfg_done also lags the CLEAR: it stayed high for
    // one cycle after cfg_start moved the FSM out of S_DONE, and a host that
    // polls done right after starting a run read that stale high, concluded
    // the run had already finished and measured a zero-length window. That
    // surfaced as rd_bw = 0.0 on one scenario of the char families test while
    // every other test passed, which is what a one-cycle window looks like.
    // TASK-049: a second settle stage. The error-bit accumulate is now two
    // registers behind the beat (the XOR stage, then the popcount), so the
    // trailing beat's bits land one cycle after the single-stage done rose
    // and a bench that samples o_err_bits on done read 93 for 124 (the
    // fill_mismatch_err_bits cells). Done rises two cycles late, still a
    // gate on the live condition so it falls immediately on a restart.
    // BUG-043 (2026-12-06): the compare moved two stages behind the beat (the
    // RID table lookup, then the address), so the last beat's mismatch lands
    // two cycles later and its error bits four cycles after the beat; done
    // now settles DONE_SETTLE = 4 cycles. Still a gate on the live condition.
    localparam int DONE_SETTLE = 4;
    logic                   w_done_cond;
    logic [DONE_SETTLE-1:0] r_done_settle;
    assign w_done_cond = (r_state == S_DONE) && (r_bursts_done == r_txn_count);
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) r_done_settle <= '0;
        else                        r_done_settle <= {DONE_SETTLE{w_done_cond}}
                                                   & {r_done_settle[DONE_SETTLE-2:0], 1'b1};
    )
    // Rises DONE_SETTLE cycles late (CRC, compare and error bits settled),
    // falls immediately (run restarted).
    assign cfg_done = w_done_cond && r_done_settle[DONE_SETTLE-1];

    //==========================================================================
    // axi4_master_rd — bundles the AR/R skid buffers + protocol.
    //==========================================================================
    axi4_master_rd #(
        .SKID_DEPTH_AR (SKID_DEPTH_AR),
        .SKID_DEPTH_R  (SKID_DEPTH_R),
        .AXI_ID_WIDTH  (AXI_ID_WIDTH),
        .AXI_ADDR_WIDTH(AXI_ADDR_WIDTH),
        .AXI_DATA_WIDTH(AXI_DATA_WIDTH),
        .AXI_USER_WIDTH(AXI_USER_WIDTH)
    ) u_master_rd (
        .aclk            (aclk),
        .aresetn         (aresetn),

        // FUB AR
        .fub_axi_arid    (w_ar_id_out),
        .fub_axi_araddr  (w_ar_addr_result),
        .fub_axi_arlen   (r_burst_len - 8'd1),
        .fub_axi_arsize  (r_axi_size),
        .fub_axi_arburst (r_axi_burst),
        .fub_axi_arlock  (1'b0),
        .fub_axi_arcache (4'b0011),
        .fub_axi_arprot  (3'b000),
        .fub_axi_arqos   (4'b0000),
        .fub_axi_arregion(4'b0000),
        .fub_axi_aruser  ('0),
        .fub_axi_arvalid (fub_arvalid),
        .fub_axi_arready (fub_arready),

        // FUB R
        .fub_axi_rid     (fub_rid),
        .fub_axi_rdata   (fub_rdata),
        .fub_axi_rresp   (fub_rresp),
        .fub_axi_rlast   (fub_rlast),
        .fub_axi_ruser   (),
        .fub_axi_rvalid  (fub_rvalid),
        .fub_axi_rready  (fub_rready),

        // M-side AXI passthrough
        .m_axi_arid      (m_axi_arid),
        .m_axi_araddr    (m_axi_araddr),
        .m_axi_arlen     (m_axi_arlen),
        .m_axi_arsize    (m_axi_arsize),
        .m_axi_arburst   (m_axi_arburst),
        .m_axi_arlock    (m_axi_arlock),
        .m_axi_arcache   (m_axi_arcache),
        .m_axi_arprot    (m_axi_arprot),
        .m_axi_arqos     (m_axi_arqos),
        .m_axi_arregion  (m_axi_arregion),
        .m_axi_aruser    (m_axi_aruser),
        .m_axi_arvalid   (m_axi_arvalid),
        .m_axi_arready   (m_axi_arready),
        .m_axi_rid       (m_axi_rid),
        .m_axi_rdata     (m_axi_rdata),
        .m_axi_rresp     (m_axi_rresp),
        .m_axi_rlast     (m_axi_rlast),
        .m_axi_ruser     (m_axi_ruser),
        .m_axi_rvalid    (m_axi_rvalid),
        .m_axi_rready    (m_axi_rready),
        .busy            ()
    );

    //==========================================================================
    // Debug FIFO — only synthesized when DBG_FIFO_DEPTH > 0. Captures
    // (actual, expected, mismatch) per R beat handshake so the bench can
    // walk the disagreements rather than guessing from `o_data_error`
    // alone. When DBG_FIFO_DEPTH == 0 the generate `else` arm ties the
    // outputs to 0 and the FIFO is not built.
    //==========================================================================
    generate
        if (DBG_FIFO_DEPTH > 0) begin : g_dbg_fifo
            localparam int DBG_REC_W = 2 * DW + 1;
            logic [DBG_REC_W-1:0] w_dbg_din;
            logic [DBG_REC_W-1:0] w_dbg_dout;
            logic                 w_dbg_wr_ready_unused;

            // Captured at the compare-pipeline output (delayed to match the
            // hash latency) so the trace record's expected/mismatch line up
            // with the returned data.
            assign w_dbg_din = {r_p3_data, w_cp_expected, w_cp_mismatch};

            gaxi_fifo_sync #(
                .DATA_WIDTH (DBG_REC_W),
                .DEPTH      (DBG_FIFO_DEPTH)
            ) u_dbg_fifo (
                .axi_aclk    (aclk),
                .axi_aresetn (aresetn),
                .wr_valid    (r_p3_vld),
                .wr_ready    (w_dbg_wr_ready_unused),
                .wr_data     (w_dbg_din),
                .rd_ready    (dbg_ready),
                .rd_valid    (dbg_valid),
                .rd_data     (w_dbg_dout),
                .count       ()
            );

            assign dbg_actual   = w_dbg_dout[DBG_REC_W-1   -: DW];
            assign dbg_expected = w_dbg_dout[DBG_REC_W-1-DW -: DW];
            assign dbg_mismatch = w_dbg_dout[0];
        end else begin : g_no_dbg
            assign dbg_valid    = 1'b0;
            assign dbg_actual   = '0;
            assign dbg_expected = '0;
            assign dbg_mismatch = 1'b0;
        end
    endgenerate

endmodule : axi4_master_rd_crc_check

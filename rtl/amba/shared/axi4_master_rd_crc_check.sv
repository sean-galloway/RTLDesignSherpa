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
//   Fully decoupled AR and R: two independent dma_address_gen instances
//   walk the same descriptor in parallel. AR runs as fast as arready +
//   addr-gen pipeline allow; R consumes at the slave's rvalid rate.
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
//   Multi-id deeper OOO is a v2 extension that needs per-id contexts.
//
//   The LFSR + CRC config (seed, polynomial, width) MUST match the writer
//   side or the comparison and CRC roll-up are meaningless. The default
//   parameters here mirror axi4_master_wr_injector exactly.
//
//   ===== OUT-OF-ORDER COMPLETION =====
//
//   cfg_data_mode selects how the expected data is produced:
//     0 = LFSR phase counter. The mirror advances on every accepted R beat,
//         so the expected value depends on the ARRIVAL index. Valid only
//         while R bursts return in AR order (one ID, or an in-order
//         controller). This is the only mode that reports the CRC roll-up
//         (o_actual_crc_valid is asserted only when the run used mode 0).
//     1 = address hash. Each beat's expected word is a pure function of its
//         byte address, so the per-beat compare is correct under multi-ID /
//         out-of-order completion. No CRC roll-up is reported.
//     2 = fill pattern replicated across the bus; order-independent, no
//         CRC roll-up.
//   For an OOO-capable controller, run the multi-ID traffic in mode 1 (or 2);
//   use mode 0 only for in-order runs that need the end-to-end CRC.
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
    //   1 = COUNTER: 8-bit counter starting at cfg_axi_id[7:0], +1 per AR
    //   2 = LFSR:    8-bit Fibonacci LFSR seeded from cfg_axi_id[7:0]|1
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
    // address, so multi-id / OOO completion still validates (the per-beat
    // compare looks up f(addr) not the LFSR phase). FILL mode compares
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
    output logic                                o_actual_crc_valid,  // high with cfg_done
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
    // FSM — fully decoupled AR and R (two independent addr-gens). arvalid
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
    logic [TXN_COUNT_WIDTH-1:0]   r_r_req_count;      // R addr-gen req handshakes
    logic [TXN_COUNT_WIDTH-1:0]   r_bursts_done;      // rlast handshakes
    logic [7:0]                   r_beats_in_burst;   // beat in current R burst
    logic [GAP_WIDTH-1:0]         r_gap_left;

    //==========================================================================
    // dma_address_gen — two independent instances walking the same
    // descriptor. AR path uses u_addr_gen_ar; R path (for hash-mode
    // expected data regen) uses u_addr_gen_r.
    //
    // In hammer mode the index is the LSB of the transaction counter so
    // addresses alternate base / base+stride_0 per transaction. The mux
    // is applied identically to AR and R to keep the two paths in
    // lockstep.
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
    logic [INDEX_WIDTH-1:0]       w_r_addr_index;

    logic [INDEX_WIDTH-1:0]       w_ar_addr_index_1;
    logic [INDEX_WIDTH-1:0]       w_r_addr_index_1;
    // assigned with the index shaping below (TASK-049), after the LFSRs

    logic                         w_ar_addr_req_valid;
    logic                         w_ar_addr_req_ready;
    logic                         w_ar_addr_result_valid;
    logic                         w_ar_addr_result_ready;
    logic [AW-1:0]                w_ar_addr_result;

    logic                         w_r_addr_req_valid;
    logic                         w_r_addr_req_ready;
    logic                         w_r_addr_result_valid;
    logic                         w_r_addr_result_ready;
    logic [AW-1:0]                w_r_addr_result;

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

    dma_address_gen #(
        .ADDR_WIDTH  (AW),
        .INDEX_WIDTH (INDEX_WIDTH),
        .STRIDE_WIDTH(STRIDE_WIDTH),
        .TAG_WIDTH   (8),
        .INPUT_REG   (1'b1)
    ) u_addr_gen_r (
        .i_clk             (aclk),
        .i_rst_n           (aresetn),

        .i_cfg_base_addr   (r_base_addr),
        .i_cfg_stride_0    (r_stride_0),
        .i_cfg_stride_1    (r_stride_1),
        .i_cfg_wrap_mask_0 (r_wrap_0),
        .i_cfg_wrap_mask_1 (r_wrap_1),

        .i_req_valid       (w_r_addr_req_valid),
        .o_req_ready       (w_r_addr_req_ready),
        .i_req_index_0     (w_r_addr_index),
        .i_req_index_1     (w_r_addr_index_1),
        .i_req_tag         (8'd0),

        .o_result_valid    (w_r_addr_result_valid),
        .i_result_ready    (w_r_addr_result_ready),
        .o_result_addr     (w_r_addr_result),
        .o_result_tag      ()
    );

    //==========================================================================
    // LFSR — advances on every accepted R beat. Same logic as writer side
    // so the two LFSR streams stay phase-aligned: same total beat count
    // ⇒ same word ⇒ bit-for-bit match.
    //==========================================================================
    logic                         w_r_beat;       // accepted R beat at FUB side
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
        .enable   (w_r_beat || w_lfsr_load),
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
    logic [INDEX_WIDTH-1:0] w_ar_idx_lfsr, w_r_idx_lfsr, w_idx_seed;
    logic [INDEX_WIDTH-1:0] w_ar_idx_raw,  w_r_idx_raw,  w_idx_lo_mask;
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

    shifter_lfsr_fibonacci #(
        .WIDTH          (INDEX_WIDTH),
        .TAP_INDEX_WIDTH(12),
        .TAP_COUNT      (4)
    ) u_idx_lfsr_r (
        .clk      (aclk),
        .rst_n    (aresetn),
        .enable   ((w_r_addr_req_valid && w_r_addr_req_ready) || w_lfsr_load),
        .seed_load(w_lfsr_load),
        .seed_data(w_idx_seed),
        .taps     (ADDR_LFSR_TAPS),
        .lfsr_out (w_r_idx_lfsr),
        .lfsr_done()
    );

    assign w_ar_idx_raw  = r_addr_lfsr ? w_ar_idx_lfsr : INDEX_WIDTH'(r_ar_req_count);
    assign w_r_idx_raw  = r_addr_lfsr ? w_r_idx_lfsr : INDEX_WIDTH'(r_r_req_count);
    assign w_idx_lo_mask  = (r_idx1_shift == 4'd0) ? {INDEX_WIDTH{1'b1}}
                          : ((INDEX_WIDTH'(1) << r_idx1_shift) - INDEX_WIDTH'(1));
    // hammer mode keeps its legacy meaning: index_0 = counter LSB, index_1 = 0
    // one-bit split (TASK-060): dimension 1 = bit k, dimension 0 = the index
    // with bit k squeezed out (low k bits kept, the rest shifted down one)
    logic [INDEX_WIDTH-1:0] w_idx_bit_lo_mask, w_ar_idx_bit0, w_r_idx_bit0, w_ar_idx_bit1, w_r_idx_bit1;
    logic [4:0]             w_idx1_shift_p1;
    assign w_idx_bit_lo_mask = (INDEX_WIDTH'(1) << r_idx1_shift) - INDEX_WIDTH'(1);
    assign w_idx1_shift_p1   = 5'(r_idx1_shift) + 5'd1;
    assign w_ar_idx_bit0 = (w_ar_idx_raw & w_idx_bit_lo_mask) | ((w_ar_idx_raw >> w_idx1_shift_p1) << r_idx1_shift);
    assign w_r_idx_bit0  = (w_r_idx_raw  & w_idx_bit_lo_mask) | ((w_r_idx_raw  >> w_idx1_shift_p1) << r_idx1_shift);
    assign w_ar_idx_bit1 = (w_ar_idx_raw >> r_idx1_shift) & INDEX_WIDTH'(1);
    assign w_r_idx_bit1  = (w_r_idx_raw  >> r_idx1_shift) & INDEX_WIDTH'(1);
    assign w_ar_addr_index   = r_hammer_en ? INDEX_WIDTH'(r_ar_req_count[0])
                             : r_idx1_bit  ? w_ar_idx_bit0 : (w_ar_idx_raw & w_idx_lo_mask);
    assign w_r_addr_index   = r_hammer_en ? INDEX_WIDTH'(r_r_req_count[0])
                             : r_idx1_bit  ? w_r_idx_bit0  : (w_r_idx_raw & w_idx_lo_mask);
    assign w_ar_addr_index_1 = r_hammer_en ? INDEX_WIDTH'(0)
                             : r_idx1_bit  ? w_ar_idx_bit1
                             : (r_idx1_shift == 4'd0) ? INDEX_WIDTH'(0) : (w_ar_idx_raw >> r_idx1_shift);
    assign w_r_addr_index_1 = r_hammer_en ? INDEX_WIDTH'(0)
                             : r_idx1_bit  ? w_r_idx_bit1
                             : (r_idx1_shift == 4'd0) ? INDEX_WIDTH'(0) : (w_r_idx_raw >> r_idx1_shift);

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
        .seed_data(cfg_axi_id[7:0] | 8'h01),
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

    // ---- R path ----
    // Keep the R addr-gen producing per-burst base addresses for the
    // hash-mode expected data regen. Pop on rlast so the next burst's
    // base is in place for the following beat.
    assign w_r_addr_req_valid = (r_state == S_RUN)
                             && (r_r_req_count < r_txn_count);
    assign w_r_addr_result_ready = w_r_beat && fub_rlast;

    // Ready to absorb R beats only after the AR for this burst is on
    // the wire AND the R addr-gen has produced the base address.
    logic w_r_consuming, w_stray_beat;
    assign w_r_consuming = (r_state == S_RUN)
                        && (r_bursts_done < r_ar_issued)
                        && w_r_addr_result_valid;
    // A STRAY is an R beat with NO outstanding burst to own it (over-delivery
    // or a late return from a previous run): DRAIN it (rready high) and flag
    // it, instead of leaving it parked on the bus to desync the next run's
    // compare. A beat for an OUTSTANDING burst that we are merely not ready
    // to consume yet (S_GAP, addr-gen not ready) is NOT a stray — it waits on
    // the bus exactly as before.
    // Detect on the FUB side of the internal read skid, not the m_axi pins:
    // the skid has no same-cycle fall-through, so a pin-side detect accepted
    // the stray INTO the skid and then dropped rready -- the beat parked at
    // the skid head and poisoned the next run's first compare (the exact
    // failure this drain exists to prevent). fub_rvalid sees the parked beat
    // until it is genuinely popped.
    assign w_stray_beat  = fub_rvalid && !w_r_consuming
                        && (r_bursts_done == r_ar_issued);
    assign fub_rready    = w_r_consuming || w_stray_beat;

    //==========================================================================
    // Expected pattern data — three sources, muxed by r_data_mode:
    //   mode 0: 32-bit Fibonacci LFSR replicated across DW (phase-counter)
    //   mode 1: 32-bit Murmur3-fmix-style address hash, per-32-bit slice
    //   mode 2: cfg_fill_pattern replicated across DW
    //==========================================================================
    localparam int REPLICATION_FACTOR = (DW + 31) / 32;
    logic [REPLICATION_FACTOR*32-1:0] w_expected_replicated;
    assign w_expected_replicated = {REPLICATION_FACTOR{w_lfsr_out}};

    logic [REPLICATION_FACTOR*32-1:0] w_fill_replicated;
    assign w_fill_replicated = {REPLICATION_FACTOR{r_fill_pattern}};

    // Per-beat byte address for hash mode, anchored on w_r_addr_result (the
    // current burst's base from the R addr-gen, popped on the burst's last
    // beat). The first beat of a burst sits AT the base; every later beat is
    // the previous beat's address plus one beat, kept in r_beat_addr and
    // advanced on the handshake (the FSM below, next to r_beats_in_burst).
    // It used to be recomputed on every beat as
    // base + (r_beats_in_burst << r_axi_size): on the Nexys A7 granite build
    // at 100 MHz (2026-10-28) that adder was the front of the longest
    // harness path -- beat counter -> adder -> address hash -> 64-bit
    // compare -> o_beats_mismatched, 18 levels, 9.9 ns, 44 failing
    // endpoints across the read engines. The adder now feeds a register
    // instead of the hash; the compare still happens on the R handshake.
    logic [AW-1:0]                r_beat_addr;   // the next beat's address, while r_in_burst
    logic                         r_in_burst;    // a beat of this burst taken, its last not yet
    logic [AW-1:0]                w_byte_addr_for_beat;
    assign w_byte_addr_for_beat = r_in_burst ? r_beat_addr : w_r_addr_result;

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

    // Per-beat data mismatch, at the beat itself.
    logic w_cp_mismatch;
    // hash mode compares only the lanes the transfer covers; the other modes
    // (LFSR phase stream, fill pattern) are full-beat contracts as before
    assign w_cp_mismatch = w_r_beat && ((r_data_mode == 2'd1)
                                        ? (((fub_rdata ^ w_cp_expected) & w_lane_mask) != '0)
                                        : (fub_rdata != w_cp_expected));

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
        .load_from_cascade (w_r_beat),  // received lane-0 word, every accepted R beat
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
        else if (w_r_beat && (r_data_mode == 2'd0) && w_lane_split)
                                     r_lane_split <= 1'b1;
    end)

    assign o_actual_crc = w_crc_acc ^ {CRC_WIDTH{r_lane_split}};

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
        else                                                            r_beat_xor <= w_r_beat ? ((fub_rdata ^ w_cp_expected)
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
            r_r_req_count      <= '0;
            r_bursts_done      <= '0;
            r_beats_in_burst   <= 8'd0;
            r_beat_addr        <= '0;
            r_in_burst         <= 1'b0;
            r_gap_left         <= '0;
            o_actual_crc_valid <= 1'b0;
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
                        r_id_counter    <= cfg_axi_id[7:0];
                        r_rd_gap        <= cfg_rd_gap;
                        r_ar_req_count   <= '0;
                        r_ar_issued      <= '0;
                        r_r_req_count    <= '0;
                        r_bursts_done    <= '0;
                        r_beats_in_burst <= 8'd0;
                        r_in_burst       <= 1'b0;
                        r_gap_left       <= '0;
                        o_actual_crc_valid <= 1'b0;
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
                    // R addr-gen req
                    if (w_r_addr_req_valid && w_r_addr_req_ready) begin
                        r_r_req_count <= r_r_req_count + 1'b1;
                    end
                    // R beat handshake
                    if (w_r_beat) begin
                        // the next beat's address: this beat's plus one beat
                        r_in_burst  <= !fub_rlast;
                        r_beat_addr <= w_byte_addr_for_beat + (AW'(1) << r_axi_size);
                        if (fub_rlast) begin
                            r_beats_in_burst <= 8'd0;
                            r_bursts_done    <= r_bursts_done + 1'b1;
                            r_gap_phase      <= r_gap_phase + 3'd1;
                            if (r_bursts_done + 1'b1 == r_txn_count) begin
                                r_state            <= S_DONE;
                                o_actual_crc_valid <= (r_data_mode == 2'd0);
                            end else if (w_gap_now != '0) begin
                                r_state    <= S_GAP;
                                r_gap_left <= w_gap_now;
                            end
                        end else begin
                            r_beats_in_burst <= r_beats_in_burst + 8'd1;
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
                        r_id_counter    <= cfg_axi_id[7:0];
                        r_rd_gap        <= cfg_rd_gap;
                        r_ar_req_count   <= '0;
                        r_ar_issued      <= '0;
                        r_r_req_count    <= '0;
                        r_bursts_done    <= '0;
                        r_beats_in_burst <= 8'd0;
                        r_in_burst       <= 1'b0;
                        r_gap_left       <= '0;
                        o_actual_crc_valid <= 1'b0;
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
    logic w_done_cond;
    logic r_done_settle, r_done_settle2;
    assign w_done_cond = (r_state == S_DONE) && (r_bursts_done == r_txn_count);
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_done_settle  <= 1'b0;
            r_done_settle2 <= 1'b0;
        end else begin
            r_done_settle  <= w_done_cond;
            r_done_settle2 <= w_done_cond && r_done_settle;
        end
    )
    // Rises two cycles late (CRC and error bits settled), falls immediately
    // (run restarted).
    assign cfg_done = w_done_cond && r_done_settle2;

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
        .fub_axi_rid     (),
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
            assign w_dbg_din = {fub_rdata, w_cp_expected, w_cp_mismatch};

            gaxi_fifo_sync #(
                .DATA_WIDTH (DBG_REC_W),
                .DEPTH      (DBG_FIFO_DEPTH)
            ) u_dbg_fifo (
                .axi_aclk    (aclk),
                .axi_aresetn (aresetn),
                .wr_valid    (w_r_beat),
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

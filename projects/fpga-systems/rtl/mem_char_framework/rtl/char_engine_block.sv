// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: char_engine_block
// Purpose: The DUT-agnostic half of the DDR2 characterization harness
//
// Documentation: ddr2-characterization/flows-litedram-uart/HARNESS_PLAN.md
//==============================================================================
// Description:
//   Everything in the characterization loop that is NOT the memory controller:
//
//     chargen_regs (per-generator config, PeakRDL behind an APB window)
//       -> char_gen_unit: axi4_master_wr_injector [NUM_GEN]
//                         axi4_master_rd_crc_check   [NUM_GEN]
//                         + the N:1 merge onto ONE AXI4 master port (m_axi_*)
//       + axi_bus_meter x2 and axi_perf_latency_hist x2 tapped on that port
//
//   Extracted from ddr2_char_macro on 2026-09-10 so the pumice flow and the
//   LiteDRAM comparison flow drive their controllers with the SAME engines,
//   the same config registers and the same perf taps -- the only thing that
//   differs between the two measurements is the controller itself.
//
//   That was not true before: the LiteDRAM harness carried its own copy with a
//   single wr + single rd engine wired to a harness_csr port list that had
//   since been replaced (41 dead ports). A comparison run through two
//   different measurement paths is not an A/B, and a second copy of this spine
//   is how it drifted in the first place.
//
//   Consumers:
//     ddr2_char_macro   -> this block + pumice_top_geared (DFI out)
//     char_engine_harness (flows-litedram-uart) -> this block + litedram_core
//==============================================================================
`timescale 1ns / 1ps
`include "reset_defs.svh"

module char_engine_block
#(
    // ---- AXI4 ----
    parameter int AXI_ADDR_WIDTH   = 32,
    parameter int AXI_DATA_WIDTH   = 64,
    // AXI_ID_WIDTH=8 to match the pattern-gen engines' internal 8-bit LFSR
    // for the ID-picker (axi4_master_wr_injector slices cfg_axi_id[7:0]).
    parameter int AXI_ID_WIDTH     = 8,
    parameter int AXI_USER_WIDTH   = 8,
    parameter int AXI_STRB_WIDTH   = AXI_DATA_WIDTH / 8,
    parameter int BURST_LEN_WIDTH  = 8,
    // AXI beats per DRAM burst = DRAM_BL*DRAM_DEVICE_WIDTH/AXI_DATA_WIDTH.
    // 1 = unconstrained (the DV engine sweeps burst_len for coverage); a real
    // top sets the computed value so a software BLEN_TXN misconfig fails loud
    // instead of silently SLVERR-ing or half-writing. Passed in rather than
    // derived here: it is a property of the DRAM the block is driving, and
    // this block is deliberately DUT-agnostic.
    parameter int BURST_LEN_MULTIPLE = 1,

    // ---- Latency histograms ----
    // 1 = the histograms also keep the exact latency sum, min and max per
    // metric (axi_perf_latency_hist EXACT_STATS), read through i_hist_stat.
    // The log2 bins alone give the mean only to an octave.
    parameter bit HIST_EXACT_STATS = 1'b1,

    // ---- APB (chargen config window) ----
    parameter int APB_ADDR_WIDTH   = 12,
    parameter int APB_DATA_WIDTH   = 32,
    parameter int APB_STRB_WIDTH   = APB_DATA_WIDTH / 8,
    parameter int APB_PROT_WIDTH   = 3,

    // ---- Generator array ----
    // NUM_GEN <= NUM_BANKS is the invariant, not equality: each generator is
    // expected to SPAN NUM_BANKS/NUM_GEN banks, so two keep all eight busy.
    // NUM_BANKS is carried purely for that elaboration check.
    parameter int NUM_BANKS        = 8,
    parameter int NUM_GEN          = 4,
    // Per-generator ceiling on bursts in flight (AW/AR issued minus B/RLAST
    // received). 32, not 8, because this is the axis the latency sweep walks:
    // read bandwidth is bounded by outstanding x AxLEN / (latency + AxLEN),
    // so the knee sits near 47/AxLEN transactions -- about 47 at AxLEN=1 and
    // 13 at AxLEN=4. A ceiling of 8 put every knee below the ceiling, which
    // made the harness the limit rather than the DRAM.
    //
    // Build at the ceiling and dial DOWN at runtime: each generator's
    // AXI_ATTR.max_outstanding CSR field caps it live (0 = as built), so one
    // bitstream produces the whole curve. Raising this costs queue depth in
    // the engines and in char_gen_unit's W-order queue, which sizes itself
    // from NUM_GEN x this.
    parameter int GEN_MAX_OUTSTANDING = 32,

    // ---- Engine workload ranges ----
    parameter int TXN_COUNT_WIDTH  = 16,
    parameter int INDEX_WIDTH      = 16,
    parameter int STRIDE_WIDTH     = 24,

    // ---- Reader-engine debug FIFO depth (0 = elide) ----
    parameter int RD_DBG_FIFO_DEPTH = 0,

    // ---- Controller-side ID width ----
    // THE SAME as the generators' own. char_gen_unit puts the generator index
    // in the TOP bits of the 8-bit id rather than prepending a 9th, because
    // pumice's id width is not free: one extra bit widens every comparator in
    // its NUM_ENTRIES-wide pick cone and took the arbiter's
    // r_rd_pop -> r_wr_col_q path from 13 logic levels to 26 -- +1.100 ns to
    // -6.602 ns at 75 MHz, measured at synthesis. pumice's ID is always 8 bits.
    parameter int M_AXI_ID_WIDTH   = AXI_ID_WIDTH,

    // ---- Aliases ----
    parameter int IW = AXI_ID_WIDTH,
    parameter int PIW = M_AXI_ID_WIDTH,
    parameter int AW = AXI_ADDR_WIDTH,
    parameter int DW = AXI_DATA_WIDTH,
    parameter int UW = AXI_USER_WIDTH,
    parameter int SW = AXI_STRB_WIDTH
) (
    input  logic mc_clk,
    input  logic mc_rst_n,
    input  logic pclk,
    input  logic presetn,

    //---- Generator config window (APB -> chargen_regs) --------------------
    input  logic                        s_chargen_apb_PSEL,
    input  logic                        s_chargen_apb_PENABLE,
    output logic                        s_chargen_apb_PREADY,
    input  logic [APB_ADDR_WIDTH-1:0]   s_chargen_apb_PADDR,
    input  logic                        s_chargen_apb_PWRITE,
    input  logic [APB_DATA_WIDTH-1:0]   s_chargen_apb_PWDATA,
    input  logic [APB_STRB_WIDTH-1:0]   s_chargen_apb_PSTRB,
    input  logic [APB_PROT_WIDTH-1:0]   s_chargen_apb_PPROT,
    output logic [APB_DATA_WIDTH-1:0]   s_chargen_apb_PRDATA,
    output logic                        s_chargen_apb_PSLVERR,

    //---- Run-level aggregate status --------------------------------------
    output logic gen_wr_started,
    output logic gen_rd_started,
    output logic gen_wr_done,
    output logic gen_rd_done,
    output logic gen_any_error,
    output logic gen_crc_match,

    //---- Refresh alignment (MC-025): to the controller's refi_reload_i ----
    // When REF_ALIGN.en is set, one mc_clk pulse at each GO and one
    // REF_ALIGN.offset cycles after the launch it starts (the launch trails
    // GO by a fixed lead); 0 otherwise.
    // Leave unconnected (`.refi_reload_o()`)
    // where the controller has no reload input.
    output logic refi_reload_o,

    //---- Reader debug stream (RD_DBG_FIFO_DEPTH > 0) ----------------------
    output logic          rd_dbg_valid,
    input  logic          rd_dbg_ready,
    output logic [DW-1:0] rd_dbg_actual,
    output logic [DW-1:0] rd_dbg_expected,
    output logic          rd_dbg_mismatch,

    //---- Perf ------------------------------------------------------------
    input  logic        perf_clear,
    input  logic        perf_freeze,
    output logic [31:0] perf_wr_prod,
    output logic [31:0] perf_wr_bp,
    output logic [31:0] perf_wr_starv,
    output logic [31:0] perf_wr_idle,
    output logic [31:0] perf_rd_prod,
    output logic [31:0] perf_rd_bp,
    output logic [31:0] perf_rd_starv,
    output logic [31:0] perf_rd_idle,
    input  logic        i_hist_metric,
    input  logic [3:0]  i_hist_bin,
    // What perf_*_hist_count returns: 0 = the i_hist_bin count, 1 = latency
    // sum [31:0], 2 = sum [63:32], 3 = min, 4 = max (exact; 0 when the build
    // has HIST_EXACT_STATS=0). The total is on perf_*_hist_total either way.
    input  logic [2:0]  i_hist_stat,
    output logic [31:0] perf_wr_hist_count,
    output logic [31:0] perf_wr_hist_total,
    output logic [31:0] perf_rd_hist_count,
    output logic [31:0] perf_rd_hist_total,

    //=========================================================================
    // The merged AXI4 master -- this is the controller boundary. The write
    // engines own AW/W/B and the read engines own AR/R; the merge inside
    // char_gen_unit puts NUM_GEN masters per direction onto this one port.
    //=========================================================================
    output logic [PIW-1:0] m_axi_awid,
    output logic [AW-1:0] m_axi_awaddr,
    output logic [7:0]    m_axi_awlen,
    output logic [2:0]    m_axi_awsize,
    output logic [1:0]    m_axi_awburst,
    output logic          m_axi_awlock,
    output logic [3:0]    m_axi_awcache,
    output logic [2:0]    m_axi_awprot,
    output logic [3:0]    m_axi_awqos,
    output logic [3:0]    m_axi_awregion,
    output logic [UW-1:0] m_axi_awuser,
    output logic          m_axi_awvalid,
    input  logic          m_axi_awready,
    output logic [DW-1:0] m_axi_wdata,
    output logic [SW-1:0] m_axi_wstrb,
    output logic          m_axi_wlast,
    output logic [UW-1:0] m_axi_wuser,
    output logic          m_axi_wvalid,
    input  logic          m_axi_wready,
    input  logic [PIW-1:0] m_axi_bid,
    input  logic [1:0]    m_axi_bresp,
    input  logic [UW-1:0] m_axi_buser,
    input  logic          m_axi_bvalid,
    output logic          m_axi_bready,
    output logic [PIW-1:0] m_axi_arid,
    output logic [AW-1:0] m_axi_araddr,
    output logic [7:0]    m_axi_arlen,
    output logic [2:0]    m_axi_arsize,
    output logic [1:0]    m_axi_arburst,
    output logic          m_axi_arlock,
    output logic [3:0]    m_axi_arcache,
    output logic [2:0]    m_axi_arprot,
    output logic [3:0]    m_axi_arqos,
    output logic [3:0]    m_axi_arregion,
    output logic [UW-1:0] m_axi_aruser,
    output logic          m_axi_arvalid,
    input  logic          m_axi_arready,
    input  logic [PIW-1:0] m_axi_rid,
    input  logic [DW-1:0] m_axi_rdata,
    input  logic [1:0]    m_axi_rresp,
    input  logic          m_axi_rlast,
    input  logic [UW-1:0] m_axi_ruser,
    input  logic          m_axi_rvalid,
    output logic          m_axi_rready
);

    //=========================================================================
    // Internal AXI nets — writer drives AW/W, reader drives AR, both
    // share s_axi at the controller's slave port.
    //=========================================================================
    logic [PIW-1:0] wr_awid;   // controller side: {generator index, id}
    logic [AW-1:0] wr_awaddr;
    logic [7:0]    wr_awlen;
    logic [2:0]    wr_awsize;
    logic [1:0]    wr_awburst;
    logic          wr_awlock;
    logic [3:0]    wr_awcache, wr_awqos, wr_awregion;
    logic [2:0]    wr_awprot;
    logic [UW-1:0] wr_awuser, wr_wuser;
    logic          wr_awvalid, wr_awready;
    logic [DW-1:0] wr_wdata;
    logic [SW-1:0] wr_wstrb;
    logic          wr_wlast, wr_wvalid, wr_wready;
    logic [PIW-1:0] wr_bid;
    logic [1:0]    wr_bresp;
    logic [UW-1:0] wr_buser;
    logic          wr_bvalid, wr_bready;

    logic [PIW-1:0] rd_arid;
    logic [AW-1:0] rd_araddr;
    logic [7:0]    rd_arlen;
    logic [2:0]    rd_arsize;
    logic [1:0]    rd_arburst;
    logic          rd_arlock;
    logic [3:0]    rd_arcache, rd_arqos, rd_arregion;
    logic [2:0]    rd_arprot;
    logic [UW-1:0] rd_aruser, rd_ruser;
    logic          rd_arvalid, rd_arready;
    logic [PIW-1:0] rd_rid;
    logic [DW-1:0] rd_rdata;
    logic [1:0]    rd_rresp;
    logic          rd_rlast, rd_rvalid, rd_rready;

    //=========================================================================
    // Elaboration check: the array shape must match the device
    //=========================================================================
    // More generators than banks would put two streams on one bank and
    // manufacture conflicts the device would not otherwise see, so the number
    // coming out would not be the number the sweep thinks it is. Fewer is a
    // deliberate area trade (see the parameter comment) and is allowed -- the
    // host spreads them.
    // wr_go0..7 / rd_go0..7 in chargen_regs.rdl (eight since 2026-10-22)
    localparam int GO_BITS = 8;
    initial begin
        if (NUM_GEN > GO_BITS) begin
            $error("char_engine_block: NUM_GEN (%0d) exceeds the GO register's %0d start bits -- add wr_go/rd_go fields in chargen_regs.rdl and regenerate first",
                   NUM_GEN, GO_BITS);
            $finish;
        end
        if (NUM_GEN > NUM_BANKS) begin
            $error("char_engine_block: NUM_GEN (%0d) exceeds NUM_BANKS (%0d) -- two streams would share a bank",
                   NUM_GEN, NUM_BANKS);
            $finish;
        end
    end

    //=========================================================================
    // Generator config block: APB -> cpuif shim -> chargen_regs
    //=========================================================================
    // Same shim the controller CSR path uses (apb4_to_peakrdl), for the same
    // reason: PeakRDL's own apb4 cpuif emits an `apb4_intf.slave` port and this
    // repo has no such interface. The shim also carries the pclk -> mc_clk
    // crossing, so the host bus and the generators stay in their own domains.
    logic                        cg_cpuif_req, cg_cpuif_req_is_wr;
    logic [APB_ADDR_WIDTH-1:0]   cg_cpuif_addr;
    logic [APB_DATA_WIDTH-1:0]   cg_cpuif_wr_data, cg_cpuif_wr_biten;
    logic                        cg_cpuif_req_stall_wr, cg_cpuif_req_stall_rd;
    logic                        cg_cpuif_rd_ack, cg_cpuif_rd_err;
    logic [APB_DATA_WIDTH-1:0]   cg_cpuif_rd_data;
    logic                        cg_cpuif_wr_ack, cg_cpuif_wr_err;

    apb4_to_peakrdl #(
        .ADDR_WIDTH (APB_ADDR_WIDTH),
        .DATA_WIDTH (APB_DATA_WIDTH),
        .PROT_WIDTH (APB_PROT_WIDTH)
    ) u_chargen_shim (
        .aclk        (mc_clk),   .aresetn (mc_rst_n),
        .pclk        (pclk),     .presetn (presetn),
        .s_apb_PSEL  (s_chargen_apb_PSEL),   .s_apb_PENABLE(s_chargen_apb_PENABLE),
        .s_apb_PREADY(s_chargen_apb_PREADY), .s_apb_PADDR  (s_chargen_apb_PADDR),
        .s_apb_PWRITE(s_chargen_apb_PWRITE), .s_apb_PWDATA (s_chargen_apb_PWDATA),
        .s_apb_PSTRB (s_chargen_apb_PSTRB),  .s_apb_PPROT  (s_chargen_apb_PPROT),
        .s_apb_PRDATA(s_chargen_apb_PRDATA), .s_apb_PSLVERR(s_chargen_apb_PSLVERR),
        .cpuif_req         (cg_cpuif_req),
        .cpuif_req_is_wr   (cg_cpuif_req_is_wr),
        .cpuif_addr        (cg_cpuif_addr),
        .cpuif_wr_data     (cg_cpuif_wr_data),
        .cpuif_wr_biten    (cg_cpuif_wr_biten),
        .cpuif_req_stall_wr(cg_cpuif_req_stall_wr),
        .cpuif_req_stall_rd(cg_cpuif_req_stall_rd),
        .cpuif_rd_ack      (cg_cpuif_rd_ack),
        .cpuif_rd_err      (cg_cpuif_rd_err),
        .cpuif_rd_data     (cg_cpuif_rd_data),
        .cpuif_wr_ack      (cg_cpuif_wr_ack),
        .cpuif_wr_err      (cg_cpuif_wr_err)
    );

    chargen_regs_pkg::chargen_regs__out_t cg_out;
    chargen_regs_pkg::chargen_regs__in_t  cg_in;

    // The regblock's slot count is a build choice (chargen_regs.f = eight,
    // chargen_regs_g4.f = four; see chargen_regs.rdl). A generator with no
    // slot would index past the array, so a filelist that pairs the four-slot
    // block with NUM_GEN > 4 stops here instead of building.
    localparam int CG_SLOTS = $size(cg_out.WR_GEN);
    if (NUM_GEN > CG_SLOTS) begin : g_cg_slots_short
        $error("char_engine_block: NUM_GEN (%0d) exceeds the chargen_regs build's %0d generator slots -- use filelists/chargen_regs.f, not chargen_regs_g4.f",
               NUM_GEN, CG_SLOTS);
    end

    chargen_regs u_chargen_regs (
        .clk                   (mc_clk),
        .rst                   (~mc_rst_n),
        .s_cpuif_req           (cg_cpuif_req),
        .s_cpuif_req_is_wr     (cg_cpuif_req_is_wr),
        .s_cpuif_addr          (cg_cpuif_addr[10:0]),
        .s_cpuif_wr_data       (cg_cpuif_wr_data),
        .s_cpuif_wr_biten      (cg_cpuif_wr_biten),
        .s_cpuif_req_stall_wr  (cg_cpuif_req_stall_wr),
        .s_cpuif_req_stall_rd  (cg_cpuif_req_stall_rd),
        .s_cpuif_rd_ack        (cg_cpuif_rd_ack),
        .s_cpuif_rd_err        (cg_cpuif_rd_err),
        .s_cpuif_rd_data       (cg_cpuif_rd_data),
        .s_cpuif_wr_ack        (cg_cpuif_wr_ack),
        .s_cpuif_wr_err        (cg_cpuif_wr_err),
        .hwif_in               (cg_in),
        .hwif_out              (cg_out)
    );

    //=========================================================================
    // Launch: gather the sixteen singlepulse GO bits into two vectors
    //=========================================================================
    // singlepulse is a per-field property and a field must be one bit, so the
    // register is written out bit by bit and re-assembled here. It is still one
    // host write and one start edge -- which is the entire point. A per-
    // generator start register would mean generator 0 had been running for
    // however long it took the host to program generator 15, and that skew is
    // what produced meaningless zero-utilization windows on rapids.
    // The register carries GO_BITS of each direction; this block takes the low
    // NUM_GEN of them, so widening the array is an RDL edit plus a NUM_GEN
    // change and nothing here. Sliced rather than concatenated to width so a
    // NUM_GEN larger than the register can be caught at elaboration instead of
    // silently truncating a generator's start bit.
    logic [GO_BITS-1:0] w_wr_go_all, w_rd_go_all;
    assign w_wr_go_all = {cg_out.GO.wr_go7.value, cg_out.GO.wr_go6.value,
                          cg_out.GO.wr_go5.value, cg_out.GO.wr_go4.value,
                          cg_out.GO.wr_go3.value, cg_out.GO.wr_go2.value,
                          cg_out.GO.wr_go1.value, cg_out.GO.wr_go0.value};
    assign w_rd_go_all = {cg_out.GO.rd_go7.value, cg_out.GO.rd_go6.value,
                          cg_out.GO.rd_go5.value, cg_out.GO.rd_go4.value,
                          cg_out.GO.rd_go3.value, cg_out.GO.rd_go2.value,
                          cg_out.GO.rd_go1.value, cg_out.GO.rd_go0.value};

    // w_*_go_req is the host's GO as written; w_*_go is the launch the
    // generators and the started pulses see. They are the same pulse unless
    // REF_ALIGN.en is set, when the launch trails GO by REF_ALIGN_LEAD (the
    // refresh-alignment block below).
    logic [NUM_GEN-1:0] w_wr_go_req, w_rd_go_req;
    logic [NUM_GEN-1:0] w_wr_go, w_rd_go;
    assign w_wr_go_req = w_wr_go_all[NUM_GEN-1:0];
    assign w_rd_go_req = w_rd_go_all[NUM_GEN-1:0];

    //=========================================================================
    // Generator unit: N write + N read generator blocks behind one AXI4 port
    //=========================================================================
    // The generators used to reach the controller through two generated 2x1
    // bridges (bridge_ddr2_char_wr / bridge_ddr2_char_rd) instantiated right
    // here, with every master's port group written out by hand because a
    // generated bridge cannot be connected in a loop. That is gone: the array
    // and its N:1 merge are one module now, and what this block wires is a
    // single AXI4 master port that goes straight to the controller's s_axi.
    //
    // The bridges' own routing module (bridge_ddr2_char_*_xbar) was NOT the
    // problem and is not what was replaced: at two masters and one slave it is
    // a combinational grant-lock round-robin plus a one-comparator range
    // check, 88 LUTs on the read side, and char_gen_axi_mux does the same job
    // the same way. The cost was the four generated ADAPTERS wrapped around
    // it -- 1069 of the read bridge's 1123 LUTs -- which is where the two
    // skid stages per direction live and where a bridge_cam with DEPTH(16)
    // gated the address channel, capping the whole engine at 16 outstanding
    // reads however the generators were configured. See char_gen_unit.sv.
    //
    // The APB config path still goes through a bridge, and should: that is a
    // real decode over unrelated slaves. This one decoded a single range.
    //
    // The wr_*/rd_* nets are unchanged: they are what the perf meters tap and
    // what this module's master port renames, so moving the merge did not move
    // the measurement point.
    logic [NUM_GEN-1:0] w_wr_done, w_wr_crc_valid, w_wr_bresp_err;
    logic [NUM_GEN-1:0] w_rd_done, w_rd_crc_valid, w_rd_data_err;
    logic [NUM_GEN-1:0] w_rd_rresp_err, w_rd_stray_err;

    logic [TXN_COUNT_WIDTH-1:0] w_rd_beats_mism [NUM_GEN];
    logic [31:0]                w_rd_err_bits   [NUM_GEN];
    logic [TXN_COUNT_WIDTH-1:0] w_rd_stray_cnt  [NUM_GEN];
    logic [31:0]                w_wr_crc        [NUM_GEN];
    logic [31:0]                w_rd_crc        [NUM_GEN];

    char_gen_unit #(
        .AXI_ADDR_WIDTH      (AXI_ADDR_WIDTH),
        .AXI_DATA_WIDTH      (AXI_DATA_WIDTH),
        .AXI_ID_WIDTH        (AXI_ID_WIDTH),
        .AXI_USER_WIDTH      (AXI_USER_WIDTH),
        .AXI_STRB_WIDTH      (AXI_STRB_WIDTH),
        .BURST_LEN_MULTIPLE  (BURST_LEN_MULTIPLE),
        .NUM_GEN             (NUM_GEN),
        .GEN_MAX_OUTSTANDING (GEN_MAX_OUTSTANDING),
        .TXN_COUNT_WIDTH     (TXN_COUNT_WIDTH),
        .INDEX_WIDTH         (INDEX_WIDTH),
        .STRIDE_WIDTH        (STRIDE_WIDTH),
        .RD_DBG_FIFO_DEPTH   (RD_DBG_FIFO_DEPTH)
    ) u_gen_unit (
        .aclk    (mc_clk),
        .aresetn (mc_rst_n),

        .cfg_i   (cg_out),
        .wr_go_i (w_wr_go),
        .rd_go_i (w_rd_go),

        .wr_done_o       (w_wr_done),
        .wr_crc_valid_o  (w_wr_crc_valid),
        .wr_bresp_err_o  (w_wr_bresp_err),
        .wr_crc_o        (w_wr_crc),

        .rd_done_o       (w_rd_done),
        .rd_crc_valid_o  (w_rd_crc_valid),
        .rd_data_err_o   (w_rd_data_err),
        .rd_rresp_err_o  (w_rd_rresp_err),
        .rd_stray_err_o  (w_rd_stray_err),
        .rd_crc_o        (w_rd_crc),
        .rd_beats_mism_o (w_rd_beats_mism),
        .rd_err_bits_o   (w_rd_err_bits),
        .rd_stray_cnt_o  (w_rd_stray_cnt),

        .rd_dbg_valid    (rd_dbg_valid),
        .rd_dbg_ready    (rd_dbg_ready),
        .rd_dbg_actual   (rd_dbg_actual),
        .rd_dbg_expected (rd_dbg_expected),
        .rd_dbg_mismatch (rd_dbg_mismatch),

        .m_axi_awid    (wr_awid),
        .m_axi_awaddr  (wr_awaddr),
        .m_axi_awlen   (wr_awlen),
        .m_axi_awsize  (wr_awsize),
        .m_axi_awburst (wr_awburst),
        .m_axi_awlock  (wr_awlock),
        .m_axi_awcache (wr_awcache),
        .m_axi_awprot  (wr_awprot),
        .m_axi_awqos   (wr_awqos),
        .m_axi_awregion(wr_awregion),
        .m_axi_awuser  (wr_awuser),
        .m_axi_awvalid (wr_awvalid),
        .m_axi_awready (wr_awready),
        .m_axi_wdata   (wr_wdata),
        .m_axi_wstrb   (wr_wstrb),
        .m_axi_wlast   (wr_wlast),
        .m_axi_wuser   (wr_wuser),
        .m_axi_wvalid  (wr_wvalid),
        .m_axi_wready  (wr_wready),
        .m_axi_bid     (wr_bid),
        .m_axi_bresp   (wr_bresp),
        .m_axi_buser   (wr_buser),
        .m_axi_bvalid  (wr_bvalid),
        .m_axi_bready  (wr_bready),

        .m_axi_arid    (rd_arid),
        .m_axi_araddr  (rd_araddr),
        .m_axi_arlen   (rd_arlen),
        .m_axi_arsize  (rd_arsize),
        .m_axi_arburst (rd_arburst),
        .m_axi_arlock  (rd_arlock),
        .m_axi_arcache (rd_arcache),
        .m_axi_arprot  (rd_arprot),
        .m_axi_arqos   (rd_arqos),
        .m_axi_arregion(rd_arregion),
        .m_axi_aruser  (rd_aruser),
        .m_axi_arvalid (rd_arvalid),
        .m_axi_arready (rd_arready),
        .m_axi_rid     (rd_rid),
        .m_axi_rdata   (rd_rdata),
        .m_axi_rresp   (rd_rresp),
        .m_axi_rlast   (rd_rlast),
        .m_axi_ruser   (rd_ruser),
        .m_axi_rvalid  (rd_rvalid),
        .m_axi_rready  (rd_rready)
    );

    //=========================================================================
    // Launched mask + run-level aggregation
    //=========================================================================
    // A generator counts as in-flight from its GO pulse until its done. The
    // mask latches at launch and holds until reset, so "all done" means all of
    // the ones we started -- see the port comment for why an AND over all
    // sixteen would be wrong.
    //
    // The mask only ever ACCUMULATES, and that is safe rather than sloppy,
    // because an engine's done is a held level rather than a pulse. A second
    // run that launches a different subset leaves the previous run's
    // generators marked launched, but they are also still reporting done, so
    // they contribute a constant 1 and the aggregate tracks only the ones
    // actually running. Clearing the mask per run would need a clear pulse the
    // host has to remember to send, and forgetting it would report done
    // early -- a worse failure than carrying a stale bit that reads as
    // finished because it IS finished.
    logic [NUM_GEN-1:0] r_wr_launched, r_rd_launched;

    `ALWAYS_FF_RST(mc_clk, mc_rst_n,
        if (`RST_ASSERTED(mc_rst_n)) begin
            r_wr_launched <= '0;
            r_rd_launched <= '0;
        end else begin
            r_wr_launched <= r_wr_launched | w_wr_go;
            r_rd_launched <= r_rd_launched | w_rd_go;
        end
    )

    assign gen_wr_started = |w_wr_go;
    assign gen_rd_started = |w_rd_go;

    // Refresh alignment (memory-controllers MC-025, BUG-005). Off
    // (REF_ALIGN.en clear), GO is the launch and nothing here acts. Armed:
    //  - GO reloads the controller's tREFI countdown at once (pulse at GO + 1)
    //    and is held, not launched;
    //  - the launch fires REF_ALIGN_LEAD cycles after GO, with the GO bits
    //    that were held;
    //  - the launch loads the offset, and a second reload fires at
    //    launch + offset + 1.
    // A GO while one is held is folded into it and restarts the lead (the
    // host writes every bit of a launch in one GO write).
    //
    // Why both (BUG-005, 2026-11-29). Before, the only reload was at
    // launch + offset + 1, and two things the host's GO set still reached the
    // pass. The countdown left from the previous pass ran through the offset
    // window and could fire a refresh inside it; that is why only offset 0
    // repeated on the board. And a refresh that fell due just before GO was
    // still precharging or inside tRFC at the launch, so the first commands
    // waited a time set by GO (the 13-cycle, one-tRFC draws). The reload at GO
    // stops a new refresh falling due before GO + tREFI. The lead lets one
    // already under way finish first: it covers the refresh's precharge plus
    // tRFC (13 cycles at 100 MHz) with margin.
    localparam int REF_ALIGN_LEAD = 64;

    logic                w_ra_en;
    logic                w_go_req;
    logic                w_launch;
    logic                r_lead_busy;
    logic [6:0]          r_lead_cnt;
    logic [NUM_GEN-1:0]  r_wr_go_held, r_rd_go_held;
    logic [NUM_GEN-1:0]  r_wr_go_lead, r_rd_go_lead;
    logic                r_ra_busy;
    logic [15:0]         r_ra_cnt;
    logic                r_refi_reload;
    assign w_ra_en  = cg_out.REF_ALIGN.en.value;
    assign w_go_req = |w_wr_go_req || |w_rd_go_req;
    assign w_wr_go  = w_ra_en ? r_wr_go_lead : w_wr_go_req;
    assign w_rd_go  = w_ra_en ? r_rd_go_lead : w_rd_go_req;
    assign w_launch = |w_wr_go || |w_rd_go;

    `ALWAYS_FF_RST(mc_clk, mc_rst_n,
        if (`RST_ASSERTED(mc_rst_n)) begin
            r_lead_busy  <= 1'b0;
            r_lead_cnt   <= '0;
            r_wr_go_held <= '0;
            r_rd_go_held <= '0;
            r_wr_go_lead <= '0;
            r_rd_go_lead <= '0;
        end else begin
            r_wr_go_lead <= '0;
            r_rd_go_lead <= '0;
            if (w_ra_en && w_go_req) begin
                r_lead_busy  <= 1'b1;
                r_lead_cnt   <= 7'(REF_ALIGN_LEAD - 2);
                r_wr_go_held <= r_wr_go_held | w_wr_go_req;
                r_rd_go_held <= r_rd_go_held | w_rd_go_req;
            end else if (r_lead_busy) begin
                if (r_lead_cnt == '0) begin
                    r_lead_busy  <= 1'b0;
                    r_wr_go_lead <= r_wr_go_held;
                    r_rd_go_lead <= r_rd_go_held;
                    r_wr_go_held <= '0;
                    r_rd_go_held <= '0;
                end else begin
                    r_lead_cnt <= r_lead_cnt - 7'd1;
                end
            end
        end
    )

    `ALWAYS_FF_RST(mc_clk, mc_rst_n,
        if (`RST_ASSERTED(mc_rst_n)) begin
            r_ra_busy     <= 1'b0;
            r_ra_cnt      <= '0;
            r_refi_reload <= 1'b0;
        end else begin
            r_refi_reload <= 1'b0;
            if (w_ra_en && w_go_req) begin
                r_refi_reload <= 1'b1;
            end
            if (w_launch && w_ra_en) begin
                r_ra_busy <= (cg_out.REF_ALIGN.offset.value != 16'd0);
                r_ra_cnt  <= cg_out.REF_ALIGN.offset.value - 16'd1;
                if (cg_out.REF_ALIGN.offset.value == 16'd0) r_refi_reload <= 1'b1;
            end else if (r_ra_busy) begin
                if (r_ra_cnt == 16'd0) begin
                    r_ra_busy     <= 1'b0;
                    r_refi_reload <= 1'b1;
                end else begin
                    r_ra_cnt <= r_ra_cnt - 16'd1;
                end
            end
        end
    )
    assign refi_reload_o = r_refi_reload;

    // Nothing launched is not "done" -- it is "not started". Reporting done
    // before a run begins would let the harness close its measurement window
    // on an empty interval and call the result zero. A launch still held by
    // the refresh-alignment lead is not done either: the generators still
    // show the last run finished.
    assign gen_wr_done = (r_wr_launched != '0) && !r_lead_busy &&
                         ((w_wr_done & r_wr_launched) == r_wr_launched);
    assign gen_rd_done = (r_rd_launched != '0) && !r_lead_busy &&
                         ((w_rd_done & r_rd_launched) == r_rd_launched);

    assign gen_any_error = |w_wr_bresp_err | |w_rd_data_err |
                           |w_rd_rresp_err | |w_rd_stray_err;

    //=========================================================================
    // CRC aggregate -- every launched pair matched
    //=========================================================================
    // THE CONVENTION THIS ASSUMES, stated because it is an assumption in
    // hardware and not something the RTL can check: writer i and reader i are
    // programmed as a MATCHED PAIR over the same address pattern on bank i.
    // That is what the register layout is designed for -- identical config
    // blocks for WR_GEN[i] and RD_GEN[i] -- and the host asserts it when it
    // programs them. A host that pairs them differently will see this bit go
    // low while the per-generator CRCs in chargen_regs are individually fine,
    // which is the right failure: loud, and localisable by reading the pairs.
    //
    // Only pairs where BOTH ends were launched participate. A write-only sweep
    // has no reader to compare against, and demanding a match there would
    // report corruption on a run that never read anything.
    logic [NUM_GEN-1:0] w_pair_launched, w_pair_ok;

    assign w_pair_launched = r_wr_launched & r_rd_launched;

    generate
    for (genvar g = 0; g < NUM_GEN; g++) begin : g_crc_pair
        assign w_pair_ok[g] = w_wr_crc_valid[g] & w_rd_crc_valid[g] &
                              (w_wr_crc[g] == w_rd_crc[g]);
    end
    endgenerate

    // No matched pair ran => nothing was verified, so this is NOT a pass.
    assign gen_crc_match = (w_pair_launched != '0) &&
                           ((w_pair_ok & w_pair_launched) == w_pair_launched);

    //=========================================================================
    // Status back into the register block
    //=========================================================================
    always_comb begin
        for (int g = 0; g < NUM_GEN; g++) begin
            cg_in.WR_GEN[g].STATUS.done.next        = w_wr_done[g];
            cg_in.WR_GEN[g].STATUS.crc_valid.next   = w_wr_crc_valid[g];
            cg_in.WR_GEN[g].STATUS.bresp_error.next = w_wr_bresp_err[g];
            cg_in.WR_GEN[g].EXPECTED_CRC.crc.next = w_wr_crc[g];

            cg_in.RD_GEN[g].STATUS.done.next             = w_rd_done[g];
            cg_in.RD_GEN[g].STATUS.crc_valid.next        = w_rd_crc_valid[g];
            cg_in.RD_GEN[g].STATUS.data_error.next       = w_rd_data_err[g];
            cg_in.RD_GEN[g].STATUS.rresp_error.next      = w_rd_rresp_err[g];
            cg_in.RD_GEN[g].STATUS.stray_beat_error.next = w_rd_stray_err[g];
            cg_in.RD_GEN[g].ACTUAL_CRC.crc.next        = w_rd_crc[g];
            cg_in.RD_GEN[g].BEATS_MISM.beats.next        = 32'(w_rd_beats_mism[g]);
            cg_in.RD_GEN[g].ERR_BITS.beats.next          = w_rd_err_bits[g];
            cg_in.RD_GEN[g].STRAY_BEATS.beats.next       = 32'(w_rd_stray_cnt[g]);
        end

        // Roll-ups: a poll costs one read instead of sixteen.
        cg_in.DONE.wr_done.next = 8'(w_wr_done);
        cg_in.DONE.rd_done.next = 8'(w_rd_done);

        cg_in.ERRORS.wr_bresp_error.next = 8'(w_wr_bresp_err);
        // Any read-side error at all -- the per-generator STATUS says which.
        cg_in.ERRORS.rd_any_error.next   = 8'(w_rd_data_err) | 8'(w_rd_rresp_err) | 8'(w_rd_stray_err);

        // Identity, from this instance's own parameters, so the count the host
        // programs cannot drift from the count that was compiled.
        cg_in.GEN_CONFIG.num_wr_gen.next = 8'(NUM_GEN);
        cg_in.GEN_CONFIG.num_rd_gen.next = 8'(NUM_GEN);
        cg_in.GEN_CONFIG.num_banks.next  = 8'(NUM_BANKS);
        cg_in.BLOCK_ID.id.next        = 32'h4347454E;   // "CGEN"
    end



    //=========================================================================
    // Perf blocks: bus meters + latency histograms, tapped on the internal
    // AXI wires between the engines and the controller's s_axi port.
    //=========================================================================
    // Ignore per-channel arrays -- we run aggregate-only with NUM_CHANNELS=1.
    logic [15:0] w_wr_meter_ch_prod   [1];
    logic [15:0] w_wr_meter_ch_bp     [1];
    logic [15:0] w_wr_meter_ch_starv  [1];
    logic [15:0] w_wr_meter_ch_idle   [1];
    logic [3:0]  w_wr_meter_ch_overflow;
    logic [15:0] w_rd_meter_ch_prod   [1];
    logic [15:0] w_rd_meter_ch_bp     [1];
    logic [15:0] w_rd_meter_ch_starv  [1];
    logic [15:0] w_rd_meter_ch_idle   [1];
    logic [3:0]  w_rd_meter_ch_overflow;

    // WR-side data-channel meter (W handshake).
    axi_bus_meter #(
        .NUM_CHANNELS (1)
    ) u_meter_wr (
        .aclk           (mc_clk),
        .aresetn        (mc_rst_n),
        .i_clear        (perf_clear),
        .i_freeze       (perf_freeze),
        .i_valid        (wr_wvalid),
        .i_ready        (wr_wready),
        .i_channel_id   ('0),
        .i_channel_valid(1'b1),
        .o_agg_productive   (perf_wr_prod),
        .o_agg_backpressure (perf_wr_bp),
        .o_agg_starvation   (perf_wr_starv),
        .o_agg_idle         (perf_wr_idle),
        .o_ch_productive    (w_wr_meter_ch_prod),
        .o_ch_backpressure  (w_wr_meter_ch_bp),
        .o_ch_starvation    (w_wr_meter_ch_starv),
        .o_ch_idle          (w_wr_meter_ch_idle),
        .o_ch_overflow      (w_wr_meter_ch_overflow)
    );

    // RD-side data-channel meter (R handshake).
    axi_bus_meter #(
        .NUM_CHANNELS (1)
    ) u_meter_rd (
        .aclk           (mc_clk),
        .aresetn        (mc_rst_n),
        .i_clear        (perf_clear),
        .i_freeze       (perf_freeze),
        .i_valid        (rd_rvalid),
        .i_ready        (rd_rready),
        .i_channel_id   ('0),
        .i_channel_valid(1'b1),
        .o_agg_productive   (perf_rd_prod),
        .o_agg_backpressure (perf_rd_bp),
        .o_agg_starvation   (perf_rd_starv),
        .o_agg_idle         (perf_rd_idle),
        .o_ch_productive    (w_rd_meter_ch_prod),
        .o_ch_backpressure  (w_rd_meter_ch_bp),
        .o_ch_starvation    (w_rd_meter_ch_starv),
        .o_ch_idle          (w_rd_meter_ch_idle),
        .o_ch_overflow      (w_rd_meter_ch_overflow)
    );

    // Latency hist: WR side tracks AW -> B (single metric).
    // MAX_OUTSTANDING sizes the timestamp FIFO. A command arriving at a
    // full FIFO degrades SILENTLY (never timestamped, missing from
    // o_hist_total -- see the o_cmd_block comment in the hist RTL), and
    // with o_cmd_block unconsumed here the FIFO must cover the WHOLE
    // engine-side admission domain. Depth 8 lost up to 31/64 samples in the
    // sim multiid_min profile (pumice BUG-010 (was PUMICE-020) MISSING side);
    // 32 covered one generator. The hist sits on the MERGED port behind
    // NUM_GEN generators that each admit GEN_MAX_OUTSTANDING, so the domain
    // is their product: at a fixed 32, two to four generators at 32 each
    // lost 7 to 40 of 64k to 128k reads on the board (pumice ISSUE-025, the
    // same cells on granite and pumice). Sized to the product so no admitted
    // command can find the FIFO full.
    localparam int HIST_DEPTH = NUM_GEN * GEN_MAX_OUTSTANDING;

    logic [31:0] w_wr_hist_bin_count, w_rd_hist_bin_count;
    logic [63:0] w_wr_lat_sum, w_rd_lat_sum;
    logic [31:0] w_wr_lat_min, w_rd_lat_min, w_wr_lat_max, w_rd_lat_max;

    // i_hist_stat picks what the count register returns (see the port).
    function automatic logic [31:0] hist_stat_sel(
        input logic [2:0] sel, input logic [31:0] bin_count,
        input logic [63:0] lat_sum, input logic [31:0] lat_min,
        input logic [31:0] lat_max);
        case (sel)
            3'd1:    hist_stat_sel = lat_sum[31:0];
            3'd2:    hist_stat_sel = lat_sum[63:32];
            3'd3:    hist_stat_sel = lat_min;
            3'd4:    hist_stat_sel = lat_max;
            default: hist_stat_sel = bin_count;
        endcase
    endfunction
    assign perf_wr_hist_count = hist_stat_sel(i_hist_stat, w_wr_hist_bin_count,
                                              w_wr_lat_sum, w_wr_lat_min, w_wr_lat_max);
    assign perf_rd_hist_count = hist_stat_sel(i_hist_stat, w_rd_hist_bin_count,
                                              w_rd_lat_sum, w_rd_lat_min, w_rd_lat_max);
    axi_perf_latency_hist #(
        .ID_WIDTH        (PIW),   // pumice side, {master index, id}
        .NUM_CHANNELS    (1),
        .MAX_OUTSTANDING (HIST_DEPTH),
        .NUM_BINS        (16),
        .IS_READ         (1'b0),
        .EXACT_STATS     (HIST_EXACT_STATS)
    ) u_hist_wr (
        .aclk       (mc_clk),
        .aresetn    (mc_rst_n),
        // Backpressure request; not consumed here.
        .o_cmd_block  (),
        .o_sample_lost(),
        .i_clear    (perf_clear),
        .i_freeze   (perf_freeze),
        .cmd_valid  (wr_awvalid),
        .cmd_ready  (wr_awready),
        .cmd_id     (wr_awid),
        .data_valid (wr_wvalid),
        .data_ready (wr_wready),
        .data_last  (wr_wlast),
        .data_id    (wr_awid),   // AW id -- WR data has no id
        .resp_valid (wr_bvalid),
        .resp_ready (wr_bready),
        .resp_id    (wr_bid),
        .i_hist_metric (1'b0),   // WR ignores metric bit
        .i_hist_bin    (i_hist_bin),
        .o_hist_count  (w_wr_hist_bin_count),
        .o_hist_total  (perf_wr_hist_total),
        .o_lat_sum     (w_wr_lat_sum),
        .o_lat_min     (w_wr_lat_min),
        .o_lat_max     (w_wr_lat_max)
    );

    // Latency hist: RD side tracks AR -> firstR / RLAST (metric selects).
    // MAX_OUTSTANDING: same sizing contract as the WR hist above.
    axi_perf_latency_hist #(
        .ID_WIDTH        (PIW),   // pumice side, {master index, id}
        .NUM_CHANNELS    (1),
        .MAX_OUTSTANDING (HIST_DEPTH),
        .NUM_BINS        (16),
        .IS_READ         (1'b1),
        .EXACT_STATS     (HIST_EXACT_STATS)
    ) u_hist_rd (
        .aclk       (mc_clk),
        .aresetn    (mc_rst_n),
        // Backpressure request; not consumed here.
        .o_cmd_block  (),
        .o_sample_lost(),
        .i_clear    (perf_clear),
        .i_freeze   (perf_freeze),
        .cmd_valid  (rd_arvalid),
        .cmd_ready  (rd_arready),
        .cmd_id     (rd_arid),
        .data_valid (rd_rvalid),
        .data_ready (rd_rready),
        .data_last  (rd_rlast),
        .data_id    (rd_rid),
        .resp_valid (1'b0),
        .resp_ready (1'b0),
        .resp_id    ('0),
        .i_hist_metric (i_hist_metric),
        .i_hist_bin    (i_hist_bin),
        .o_hist_count  (w_rd_hist_bin_count),
        .o_hist_total  (perf_rd_hist_total),
        .o_lat_sum     (w_rd_lat_sum),
        .o_lat_min     (w_rd_lat_min),
        .o_lat_max     (w_rd_lat_max)
    );

    // Per-channel arrays are unused when NUM_CHANNELS=1 -- silence lint.
    /* verilator lint_off UNUSED */
    wire _unused_perf = &{1'b0,
        w_wr_meter_ch_prod[0], w_wr_meter_ch_bp[0],
        w_wr_meter_ch_starv[0], w_wr_meter_ch_idle[0],
        w_wr_meter_ch_overflow,
        w_rd_meter_ch_prod[0], w_rd_meter_ch_bp[0],
        w_rd_meter_ch_starv[0], w_rd_meter_ch_idle[0],
        w_rd_meter_ch_overflow,
        1'b0};
    /* verilator lint_on UNUSED */


    //=========================================================================
    // Controller boundary: one skid stage per channel
    //=========================================================================
    // These are register stages, not buffering for its own sake, and they are
    // load-bearing for TIMING rather than for throughput.
    //
    // The two generated data bridges used to sit here, and their slave-side
    // adapter contributed exactly this: a skid per channel between the
    // generator array and the controller's s_axi. Removing the bridges took
    // the registers with them, and the board build went from +0.003 ns with
    // zero failing endpoints to -5.8 ns with about a thousand -- measured, not
    // inferred: the same pumice RTL, rebuilt against the pre-refactor harness,
    // closes; against the bridgeless one it does not.
    //
    // The failing paths were reported INSIDE pumice (the arbiter's
    // r_rd_pop -> r_wr_col_q cone, the row predictor, the read CAM), which is
    // why this took a worktree A/B to pin down rather than a look at the
    // timing report. That cone closes by single-digit picoseconds when it
    // closes at all, so it has no tolerance for a change in how its s_axi
    // inputs are driven or placed. Driving the controller's slave port from
    // combinational logic across the whole generator merge is such a change.
    //
    // Depths match what the bridge adapters used: 2 on the address and
    // response channels, 4 on the data channels. Keeping the perf meters and
    // histograms tapped on wr_*/rd_* -- the generator side -- means the
    // measurement point did not move either.
    localparam int SKID_AW_W = PIW + AW + 8 + 3 + 2 + 1 + 4 + 3 + 4 + 4 + UW;
    localparam int SKID_W_W  = DW + SW + 1 + UW;
    localparam int SKID_B_W  = PIW + 2 + UW;
    localparam int SKID_R_W  = PIW + DW + 2 + 1 + UW;

    gaxi_skid_buffer #(.DATA_WIDTH(SKID_AW_W), .DEPTH(2)) u_skid_aw (
        .axi_aclk (mc_clk), .axi_aresetn (mc_rst_n),
        .wr_valid (wr_awvalid), .wr_ready (wr_awready),
        .wr_data  ({wr_awid, wr_awaddr, wr_awlen, wr_awsize, wr_awburst,
                    wr_awlock, wr_awcache, wr_awprot, wr_awqos, wr_awregion,
                    wr_awuser}),
        .count    (), .rd_count (),
        .rd_valid (m_axi_awvalid), .rd_ready (m_axi_awready),
        .rd_data  ({m_axi_awid, m_axi_awaddr, m_axi_awlen, m_axi_awsize,
                    m_axi_awburst, m_axi_awlock, m_axi_awcache, m_axi_awprot,
                    m_axi_awqos, m_axi_awregion, m_axi_awuser})
    );

    gaxi_skid_buffer #(.DATA_WIDTH(SKID_W_W), .DEPTH(4)) u_skid_w (
        .axi_aclk (mc_clk), .axi_aresetn (mc_rst_n),
        .wr_valid (wr_wvalid), .wr_ready (wr_wready),
        .wr_data  ({wr_wdata, wr_wstrb, wr_wlast, wr_wuser}),
        .count    (), .rd_count (),
        .rd_valid (m_axi_wvalid), .rd_ready (m_axi_wready),
        .rd_data  ({m_axi_wdata, m_axi_wstrb, m_axi_wlast, m_axi_wuser})
    );

    gaxi_skid_buffer #(.DATA_WIDTH(SKID_B_W), .DEPTH(2)) u_skid_b (
        .axi_aclk (mc_clk), .axi_aresetn (mc_rst_n),
        .wr_valid (m_axi_bvalid), .wr_ready (m_axi_bready),
        .wr_data  ({m_axi_bid, m_axi_bresp, m_axi_buser}),
        .count    (), .rd_count (),
        .rd_valid (wr_bvalid), .rd_ready (wr_bready),
        .rd_data  ({wr_bid, wr_bresp, wr_buser})
    );

    gaxi_skid_buffer #(.DATA_WIDTH(SKID_AW_W), .DEPTH(2)) u_skid_ar (
        .axi_aclk (mc_clk), .axi_aresetn (mc_rst_n),
        .wr_valid (rd_arvalid), .wr_ready (rd_arready),
        .wr_data  ({rd_arid, rd_araddr, rd_arlen, rd_arsize, rd_arburst,
                    rd_arlock, rd_arcache, rd_arprot, rd_arqos, rd_arregion,
                    rd_aruser}),
        .count    (), .rd_count (),
        .rd_valid (m_axi_arvalid), .rd_ready (m_axi_arready),
        .rd_data  ({m_axi_arid, m_axi_araddr, m_axi_arlen, m_axi_arsize,
                    m_axi_arburst, m_axi_arlock, m_axi_arcache, m_axi_arprot,
                    m_axi_arqos, m_axi_arregion, m_axi_aruser})
    );

    gaxi_skid_buffer #(.DATA_WIDTH(SKID_R_W), .DEPTH(4)) u_skid_r (
        .axi_aclk (mc_clk), .axi_aresetn (mc_rst_n),
        .wr_valid (m_axi_rvalid), .wr_ready (m_axi_rready),
        .wr_data  ({m_axi_rid, m_axi_rdata, m_axi_rresp, m_axi_rlast,
                    m_axi_ruser}),
        .count    (), .rd_count (),
        .rd_valid (rd_rvalid), .rd_ready (rd_rready),
        .rd_data  ({rd_rid, rd_rdata, rd_rresp, rd_rlast, rd_ruser})
    );

endmodule : char_engine_block

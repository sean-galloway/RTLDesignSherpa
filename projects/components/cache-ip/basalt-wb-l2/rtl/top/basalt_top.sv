// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: basalt_top
// Purpose: basalt, the memory-side write-back L2 (basalt TASK-001): an
//   AXI4 slave toward onyx's memory port and an AXI4 master toward memory,
//   per the PRD's D1-D12 rulings (v0.4, 2026-12-01). Standalone-testable
//   with BFM masters and a BFM memory.
//
// Documentation: projects/components/cache-ip/basalt-wb-l2/PRD.md
//                projects/components/cache-ip/basalt-wb-l2/docs/basalt_mas/basalt_mas_index.md
// Subsystem: basalt (cache-ip)
//
// Author: sean galloway
// Created: 2026-12-02
//==============================================================================
// Module: basalt_top
//==============================================================================
// Description:
//   basalt_rtab (AR skid, read table, line buffers, hit engine, R pick),
//   basalt_ctrl (pick, lookup, verdicts, MSHRs, write slot, read slot,
//   memory AR, memory R routing, the array write port), basalt_tag_array,
//   l1_data_array (SYNC_READ, block RAM), l1_repl, basalt_victim (victim
//   buffer and master write sequencer), basalt_counters, and the house
//   axi4_master_rd / axi4_master_wr skids on the memory side.
// Parameters (HAS Table 5.1):
//   ADDR_WIDTH 32; BUS_WIDTH 64; LINE_BYTES 64 (the family's)
//   AXI_ID_WIDTH   -- both ports; holds MSHR_COUNT + 1 read IDs
//   AXI_USER_WIDTH -- USER bits (not carried through the array)
//   CACHE_KB, WAYS -- capacity and associativity; SETS derived, power of 2
//   BANKS          -- 1 (PRD D5 reserves 2 and 4; not built)
//   MSHR_COUNT     -- 1 to 16 (PRD D6)
//   VICTIM_DEPTH   -- 1 to 8 (PRD D7)
//   WR_SLOTS       -- upstream write slots, 2 to 4 (basalt TASK-003)
//   REPL_POLICY    -- l1_pkg amber_repl_t encoding (PRD D8)
//   SLOT_PICK_T    -- the read table's overtake limit (onyx's hybrid pick)
//   RD_INFLIGHT    -- read-table entries, default MSHR_COUNT + 4
//   USE_MONITOR    -- build the D9 MonBus observer (basalt_monlite); the
//                     counters are always built
//   MON_OUT_DEPTH  -- the observer's output queue depth
//   SPEC_EN        -- 1 (default) builds the speculative memory AR at the
//                     lookup's pick (basalt TASK-006; cfg_spec_mode selects it
//                     at run time, 1 recommended); 0 builds none of it and
//                     ignores cfg_spec_mode
//==============================================================================

module basalt_top
    import l1_pkg::*;
    import ocelus_common_pkg::*;
#(
    parameter int ADDR_WIDTH     = 32,
    parameter int BUS_WIDTH      = 64,
    parameter int LINE_BYTES     = 64,
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_USER_WIDTH = 1,
    parameter int CACHE_KB       = 128,
    parameter int WAYS           = 8,
    parameter int BANKS          = 1,
    parameter int MSHR_COUNT     = 8,
    parameter int VICTIM_DEPTH   = 2,
    parameter int WR_SLOTS       = 2,
    parameter int REPL_POLICY    = int'(AMBER_REPL_LRU),
    parameter int SLOT_PICK_T    = 64,
    parameter int RD_INFLIGHT    = MSHR_COUNT + 4,
    parameter int USE_MONITOR    = 1,
    parameter int MON_OUT_DEPTH  = 16,
    parameter int SPEC_EN        = 1,
    localparam int AW     = ADDR_WIDTH,
    localparam int DW     = BUS_WIDTH,
    localparam int IW     = AXI_ID_WIDTH,
    localparam int UW     = AXI_USER_WIDTH,
    localparam int SW     = DW / 8,
    localparam int SETS   = CACHE_KB * 1024 / (LINE_BYTES * WAYS),
    localparam int SET_W  = $clog2(SETS),
    localparam int WAY_W  = $clog2(WAYS),
    localparam int LINE_W = AW - 6,
    localparam int TAG_W  = LINE_W - SET_W,
    localparam int NR     = RD_INFLIGHT,
    localparam int M      = MSHR_COUNT,
    localparam int V      = VICTIM_DEPTH,
    localparam int EW     = (NR > 1) ? $clog2(NR) : 1,
    localparam int VW     = (V > 1) ? $clog2(V) : 1,
    localparam int NB     = M + V + 2 * WR_SLOTS + 1
) (
    input  logic            aclk,
    input  logic            aresetn,

    // slave port (from onyx's mem_*)
    input  logic [IW-1:0]   s_axi_arid,
    input  logic [AW-1:0]   s_axi_araddr,
    input  logic [7:0]      s_axi_arlen,
    input  logic [2:0]      s_axi_arsize,
    input  logic [1:0]      s_axi_arburst,
    input  logic            s_axi_arlock,
    input  logic [3:0]      s_axi_arcache,
    input  logic [2:0]      s_axi_arprot,
    input  logic [3:0]      s_axi_arqos,
    input  logic [3:0]      s_axi_arregion,
    input  logic [UW-1:0]   s_axi_aruser,
    input  logic            s_axi_arvalid,
    output logic            s_axi_arready,
    output logic [IW-1:0]   s_axi_rid,
    output logic [DW-1:0]   s_axi_rdata,
    output logic [1:0]      s_axi_rresp,
    output logic            s_axi_rlast,
    output logic [UW-1:0]   s_axi_ruser,
    output logic            s_axi_rvalid,
    input  logic            s_axi_rready,
    input  logic [IW-1:0]   s_axi_awid,
    input  logic [AW-1:0]   s_axi_awaddr,
    input  logic [7:0]      s_axi_awlen,
    input  logic [2:0]      s_axi_awsize,
    input  logic [1:0]      s_axi_awburst,
    input  logic            s_axi_awlock,
    input  logic [3:0]      s_axi_awcache,
    input  logic [2:0]      s_axi_awprot,
    input  logic [3:0]      s_axi_awqos,
    input  logic [3:0]      s_axi_awregion,
    input  logic [UW-1:0]   s_axi_awuser,
    input  logic            s_axi_awvalid,
    output logic            s_axi_awready,
    input  logic [DW-1:0]   s_axi_wdata,
    input  logic [SW-1:0]   s_axi_wstrb,
    input  logic            s_axi_wlast,
    input  logic [UW-1:0]   s_axi_wuser,
    input  logic            s_axi_wvalid,
    output logic            s_axi_wready,
    output logic [IW-1:0]   s_axi_bid,
    output logic [1:0]      s_axi_bresp,
    output logic [UW-1:0]   s_axi_buser,
    output logic            s_axi_bvalid,
    input  logic            s_axi_bready,

    // master port (to memory)
    output logic [IW-1:0]   m_axi_arid,
    output logic [AW-1:0]   m_axi_araddr,
    output logic [7:0]      m_axi_arlen,
    output logic [2:0]      m_axi_arsize,
    output logic [1:0]      m_axi_arburst,
    output logic            m_axi_arlock,
    output logic [3:0]      m_axi_arcache,
    output logic [2:0]      m_axi_arprot,
    output logic [3:0]      m_axi_arqos,
    output logic [3:0]      m_axi_arregion,
    output logic [UW-1:0]   m_axi_aruser,
    output logic            m_axi_arvalid,
    input  logic            m_axi_arready,
    input  logic [IW-1:0]   m_axi_rid,
    input  logic [DW-1:0]   m_axi_rdata,
    input  logic [1:0]      m_axi_rresp,
    input  logic            m_axi_rlast,
    input  logic [UW-1:0]   m_axi_ruser,
    input  logic            m_axi_rvalid,
    output logic            m_axi_rready,
    output logic [IW-1:0]   m_axi_awid,
    output logic [AW-1:0]   m_axi_awaddr,
    output logic [7:0]      m_axi_awlen,
    output logic [2:0]      m_axi_awsize,
    output logic [1:0]      m_axi_awburst,
    output logic            m_axi_awlock,
    output logic [3:0]      m_axi_awcache,
    output logic [2:0]      m_axi_awprot,
    output logic [3:0]      m_axi_awqos,
    output logic [3:0]      m_axi_awregion,
    output logic [UW-1:0]   m_axi_awuser,
    output logic            m_axi_awvalid,
    input  logic            m_axi_awready,
    output logic [DW-1:0]   m_axi_wdata,
    output logic [SW-1:0]   m_axi_wstrb,
    output logic            m_axi_wlast,
    output logic [UW-1:0]   m_axi_wuser,
    output logic            m_axi_wvalid,
    input  logic            m_axi_wready,
    input  logic [IW-1:0]   m_axi_bid,
    input  logic [1:0]      m_axi_bresp,
    input  logic [UW-1:0]   m_axi_buser,
    input  logic            m_axi_bvalid,
    output logic            m_axi_bready,

    // MonBus observer (PRD D9, MAS 4.1): enables 1 = on, masks bit set = drop
    input  monbus_timestamp_t i_mon_time,
    output logic            mon_valid,
    input  logic            mon_ready,
    output monitor_packet_t mon_packet,
    output monbus_timestamp_t mon_timestamp,
    output logic [7:0]      mon_dropped,
    input  logic            mon_cfg_enable,
    input  logic            mon_cfg_perf_enable,
    input  logic            mon_cfg_error_enable,
    input  logic [15:0]     mon_cfg_pkt_mask,
    input  logic [15:0]     mon_cfg_perf_mask,
    input  logic [15:0]     mon_cfg_error_mask,
    input  logic            mon_cfg_addr_win_enable,
    input  logic [AW-1:0]   mon_cfg_addr_win_low,
    input  logic [AW-1:0]   mon_cfg_addr_win_high,

    // the speculative memory AR (SPEC_EN; basalt TASK-006): 0 off; 1
    // predicted (a miss among the last four read verdicts, none of them a
    // miss whose victim needed a job; the recommended setting, basalt
    // TASK-006); 2 always; 3 predicted on misses alone. Static
    // configuration.
    input  logic [1:0]      cfg_spec_mode,

    // counters (MAS 4.2)
    input  logic            cnt_clear,
    output logic [31:0]     cnt_rd_hit,
    output logic [31:0]     cnt_rd_miss,
    output logic [31:0]     cnt_wr_alloc,
    output logic [31:0]     cnt_wr_hit,
    output logic [31:0]     cnt_wr_merge,
    output logic [31:0]     cnt_pass_rd,
    output logic [31:0]     cnt_pass_wr,
    output logic [31:0]     cnt_evict_dev,
    output logic [31:0]     cnt_mem_rd,
    output logic [31:0]     cnt_mem_wr,
    output logic [31:0]     cnt_mshr_full,
    output logic [31:0]     cnt_vict_full,
    output logic [31:0]     cnt_repl_fallback,
    output logic [31:0]     cnt_vict_err,
    output logic [31:0]     cnt_mshr_occ_sum,
    output logic [31:0]     cnt_mshr_occ_max
);

    initial begin
        if (ADDR_WIDTH != 32 || BUS_WIDTH != 64 || LINE_BYTES != 64)
            $error("basalt_top: ADDR_WIDTH 32, BUS_WIDTH 64, LINE_BYTES 64 (HAS Table 5.1)");
        if (BANKS != 1)
            $error("basalt_top: BANKS = 1 until banking is built (PRD D5)");
        if (MSHR_COUNT < 1 || MSHR_COUNT > 16)
            $error("basalt_top: MSHR_COUNT is 1 to 16");
        if (VICTIM_DEPTH < 1 || VICTIM_DEPTH > 8)
            $error("basalt_top: VICTIM_DEPTH is 1 to 8");
        if (WR_SLOTS < 2 || WR_SLOTS > 4)
            $error("basalt_top: WR_SLOTS is 2 to 4");
        if (RD_INFLIGHT < 2)
            $error("basalt_top: RD_INFLIGHT must be >= 2");
        if (WAYS < 2 || (WAYS & (WAYS - 1)) != 0)
            $error("basalt_top: WAYS must be a power of two >= 2");
    end

    // ------------------------------------------------------------------
    // Interconnect
    // ------------------------------------------------------------------
    logic                en;
    logic [NB-1:0]       busy;
    logic [NR-1:0]       elig;
    logic [AW-1:0]       e_addr   [NR];
    logic [7:0]          e_len    [NR];
    logic [2:0]          e_size   [NR];
    logic [1:0]          e_burst  [NR];
    logic [3:0]          e_cache  [NR];
    logic [2:0]          e_prot   [NR];
    logic [3:0]          e_qos    [NR];
    logic [3:0]          e_region [NR];
    logic [UW-1:0]       e_user   [NR];
    basalt_pkg::basalt_cls_t e_cls [NR];
    logic [LINE_W-1:0]   e_lo     [NR];
    logic [LINE_W-1:0]   e_hi     [NR];
    logic                vd_valid;
    logic [EW-1:0]       vd_entry;
    basalt_pkg::basalt_rv_t vd_kind;
    logic [NB-1:0]       vd_wv;
    logic [SET_W-1:0]    vd_set;
    logic [WAY_W-1:0]    vd_way;
    logic [NR-1:0]       hq;
    logic [SET_W-1:0]    hset [NR];
    logic [WAY_W-1:0]    hway [NR];
    logic                mw_valid;
    logic [EW-1:0]       mw_entry;
    logic [DW-1:0]       mw_data;
    logic [1:0]          mw_resp;
    logic [NR-1:0]       pass_space;

    logic [SET_W+2:0]    a_addr, b_addr, da_wr_addr;
    logic [WAY_W-1:0]    a_way, b_way;
    logic [DW-1:0]       a_rdata, b_rdata;
    logic                da_wr_en;
    logic [WAYS-1:0]     da_wr_way_onehot;
    logic [DW-1:0]       da_wr_wdata;
    logic [SW-1:0]       da_wr_be;

    logic [SET_W-1:0]    tg_rd_set, tg_wr_set;
    logic [WAYS-1:0]     tg_rd_valid, tg_rd_dirty, tg_wr_mask;
    logic [TAG_W-1:0]    tg_rd_tag [WAYS];
    logic                tg_wr_valid, tg_wr_dirty;
    logic [TAG_W-1:0]    tg_wr_tag;

    logic                repl_req, repl_hit, repl_update;
    logic [SET_W-1:0]    repl_set;
    logic [WAY_W-1:0]    repl_victim_way, repl_hit_way;

    logic                rsv_valid;
    logic [VW-1:0]       rsv_idx;
    logic [LINE_W-1:0]   rsv_line;
    logic [SET_W-1:0]    rsv_set;
    logic [WAY_W-1:0]    rsv_way;
    logic [V-1:0]        vic_busy, vic_copied;
    logic [VW-1:0]       vic_rd_e;
    logic [basalt_pkg::BASALT_BEAT_W:0] vic_rd_n;
    logic                vic_cp_idle;
    logic [LINE_W-1:0]   vic_line [V];
    logic [SET_W-1:0]    vic_set  [V];
    logic [WAY_W-1:0]    vic_way  [V];

    logic                pw_valid, pw_take, pw_wvalid, pw_wlast, pw_wready, pw_bvalid;
    logic [AW-1:0]       pw_addr;
    logic [7:0]          pw_len;
    logic [2:0]          pw_size, pw_prot;
    logic [1:0]          pw_burst, pw_bresp;
    logic [3:0]          pw_cache, pw_qos, pw_region;
    logic [UW-1:0]       pw_user;
    logic [DW-1:0]       pw_wdata;
    logic [SW-1:0]       pw_wstrb;

    // fub sides of the master skids
    logic [IW-1:0]  f_arid, f_rid, f_awid, f_bid;
    logic [AW-1:0]  f_araddr, f_awaddr;
    logic [7:0]     f_arlen, f_awlen;
    logic [2:0]     f_arsize, f_arprot, f_awsize, f_awprot;
    logic [1:0]     f_arburst, f_awburst, f_rresp, f_bresp;
    logic           f_arlock, f_awlock;
    logic [3:0]     f_arcache, f_arqos, f_arregion, f_awcache, f_awqos, f_awregion;
    logic [UW-1:0]  f_aruser, f_awuser, f_wuser;
    logic           f_arvalid, f_arready, f_rlast, f_rvalid, f_rready;
    logic           f_awvalid, f_awready, f_wlast, f_wvalid, f_wready, f_bvalid, f_bready;
    logic [DW-1:0]  f_rdata, f_wdata;
    logic [SW-1:0]  f_wstrb;

    logic ev_rd_hit, ev_rd_miss, ev_wr_alloc, ev_wr_hit, ev_wr_merge, ev_pass_rd,
          ev_pass_wr, ev_evict, ev_mshr_full, ev_vict_full, ev_fallback, ev_mem_rd,
          ev_mem_wr, ev_vict_err, ev_drain, ev_r_last;
    logic [LINE_W-1:0] ev_vic_line, ev_line, ev_fill_line;
    logic [7:0]        ev_aux, ev_fill_id;
    logic              ev_whole, ev_write, ev_ep, ev_dirty, ev_fill;
    logic [1:0]        ev_vic_bresp;
    logic [M-1:0]      mshr_busy;

    // ------------------------------------------------------------------
    // Units
    // ------------------------------------------------------------------
    basalt_rtab #(
        .NR(NR), .NB(NB), .AW(AW), .IW(IW), .UW(UW), .DW(DW),
        .SET_W(SET_W), .WAY_W(WAY_W)
    ) u_rtab (
        .clk(aclk), .rst_n(aresetn),
        .s_axi_arid, .s_axi_araddr, .s_axi_arlen, .s_axi_arsize, .s_axi_arburst,
        .s_axi_arlock, .s_axi_arcache, .s_axi_arprot, .s_axi_arqos, .s_axi_arregion,
        .s_axi_aruser, .s_axi_arvalid, .s_axi_arready,
        .s_axi_rid, .s_axi_rdata, .s_axi_rresp, .s_axi_rlast, .s_axi_ruser,
        .s_axi_rvalid, .s_axi_rready,
        .en_i(en), .busy_i(busy), .elig_o(elig),
        .e_addr_o(e_addr), .e_len_o(e_len), .e_size_o(e_size), .e_burst_o(e_burst),
        .e_cache_o(e_cache), .e_prot_o(e_prot), .e_qos_o(e_qos), .e_region_o(e_region),
        .e_user_o(e_user), .e_cls_o(e_cls), .e_lo_o(e_lo), .e_hi_o(e_hi),
        .vd_valid, .vd_entry, .vd_kind, .vd_wv, .vd_set, .vd_way,
        .hq_o(hq), .hset_o(hset), .hway_o(hway),
        .a_addr, .a_way, .a_rdata,
        .mw_valid, .mw_entry, .mw_data, .mw_resp, .pass_space_o(pass_space),
        .ev_r_last_o(ev_r_last)
    );

    basalt_ctrl #(
        .AW(AW), .IW(IW), .UW(UW), .DW(DW), .SETS(SETS), .WAYS(WAYS),
        .M(M), .V(V), .WS(WR_SLOTS), .NR(NR), .SLOT_PICK_T(SLOT_PICK_T),
        .SPEC_EN(SPEC_EN)
    ) u_ctrl (
        .clk(aclk), .rst_n(aresetn),
        .s_axi_awid, .s_axi_awaddr, .s_axi_awlen, .s_axi_awsize, .s_axi_awburst,
        .s_axi_awlock, .s_axi_awcache, .s_axi_awprot, .s_axi_awqos, .s_axi_awregion,
        .s_axi_awuser, .s_axi_awvalid, .s_axi_awready,
        .s_axi_wdata, .s_axi_wstrb, .s_axi_wlast, .s_axi_wuser, .s_axi_wvalid, .s_axi_wready,
        .s_axi_bid, .s_axi_bresp, .s_axi_buser, .s_axi_bvalid, .s_axi_bready,
        .en_o(en), .busy_o(busy), .elig_i(elig),
        .e_addr_i(e_addr), .e_len_i(e_len), .e_size_i(e_size), .e_burst_i(e_burst),
        .e_cache_i(e_cache), .e_prot_i(e_prot), .e_qos_i(e_qos), .e_region_i(e_region),
        .e_user_i(e_user), .e_cls_i(e_cls), .e_lo_i(e_lo), .e_hi_i(e_hi),
        .vd_valid, .vd_entry, .vd_kind, .vd_wv, .vd_set, .vd_way,
        .hq_i(hq), .hset_i(hset), .hway_i(hway),
        .mw_valid, .mw_entry, .mw_data, .mw_resp, .pass_space_i(pass_space),
        .tg_rd_set, .tg_rd_valid, .tg_rd_dirty, .tg_rd_tag,
        .tg_wr_mask, .tg_wr_set, .tg_wr_valid, .tg_wr_dirty, .tg_wr_tag,
        .repl_req, .repl_set, .repl_victim_way, .repl_hit, .repl_update, .repl_hit_way,
        .da_wr_en, .da_wr_way_onehot, .da_wr_addr, .da_wr_wdata, .da_wr_be,
        .rsv_valid, .rsv_idx, .rsv_line, .rsv_set, .rsv_way,
        .vic_busy_i(vic_busy), .vic_copied_i(vic_copied), .vic_rd_e_i(vic_rd_e), .vic_rd_n_i(vic_rd_n), .vic_cp_idle_i(vic_cp_idle), .vic_line_i(vic_line),
        .vic_set_i(vic_set), .vic_way_i(vic_way),
        .pw_valid, .pw_addr, .pw_len, .pw_size, .pw_burst, .pw_cache, .pw_prot,
        .pw_qos, .pw_region, .pw_user, .pw_take,
        .pw_wvalid, .pw_wdata, .pw_wstrb, .pw_wlast, .pw_wready, .pw_bvalid, .pw_bresp,
        .m_arid(f_arid), .m_araddr(f_araddr), .m_arlen(f_arlen), .m_arsize(f_arsize),
        .m_arburst(f_arburst), .m_arlock(f_arlock), .m_arcache(f_arcache),
        .m_arprot(f_arprot), .m_arqos(f_arqos), .m_arregion(f_arregion),
        .m_aruser(f_aruser), .m_arvalid(f_arvalid), .m_arready(f_arready),
        .m_rid(f_rid), .m_rdata(f_rdata), .m_rresp(f_rresp), .m_rlast(f_rlast),
        .m_rvalid(f_rvalid), .m_rready(f_rready),
        .ev_rd_hit_o(ev_rd_hit), .ev_rd_miss_o(ev_rd_miss), .ev_wr_alloc_o(ev_wr_alloc),
        .ev_wr_hit_o(ev_wr_hit), .ev_wr_merge_o(ev_wr_merge), .ev_pass_rd_o(ev_pass_rd),
        .ev_pass_wr_o(ev_pass_wr), .ev_evict_o(ev_evict), .ev_mshr_full_o(ev_mshr_full),
        .ev_vict_full_o(ev_vict_full), .ev_fallback_o(ev_fallback),
        .ev_mem_rd_o(ev_mem_rd), .mshr_busy_o(mshr_busy),
        .ev_line_o(ev_line), .ev_aux_o(ev_aux), .ev_whole_o(ev_whole), .ev_write_o(ev_write),
        .ev_ep_o(ev_ep), .ev_dirty_o(ev_dirty), .ev_fill_o(ev_fill),
        .ev_fill_line_o(ev_fill_line), .ev_fill_id_o(ev_fill_id),
        .cfg_spec_mode_i(cfg_spec_mode)
    );

    basalt_tag_array #(.SETS(SETS), .WAYS(WAYS), .TAG_W(TAG_W)) u_tags (
        .clk(aclk),
        .rd_set(tg_rd_set), .rd_valid(tg_rd_valid), .rd_dirty(tg_rd_dirty), .rd_tag(tg_rd_tag),
        .wr_way_mask(tg_wr_mask), .wr_set(tg_wr_set), .wr_valid(tg_wr_valid),
        .wr_dirty(tg_wr_dirty), .wr_tag(tg_wr_tag)
    );

    l1_data_array #(
        .SETS(SETS), .WAYS(WAYS), .LINE_BYTES(LINE_BYTES), .BUS_WIDTH(BUS_WIDTH),
        .SYNC_READ(1'b1)
    ) u_data (
        .clk(aclk),
        .a_addr, .a_way, .a_rdata,
        .b_addr, .b_way, .b_rdata,
        .wr_en(da_wr_en), .wr_way_onehot(da_wr_way_onehot), .wr_addr(da_wr_addr),
        .wr_wdata(da_wr_wdata), .wr_be(da_wr_be)
    );

    l1_repl #(.SETS(SETS), .WAYS(WAYS), .REPL_POLICY(REPL_POLICY)) u_repl (
        .clk(aclk), .rst_n(aresetn),
        .repl_req, .repl_set, .repl_victim_way,
        .repl_hit, .repl_update, .repl_hit_way
    );

    basalt_victim #(
        .V(V), .AW(AW), .IW(IW), .UW(UW), .DW(DW), .SET_W(SET_W), .WAY_W(WAY_W)
    ) u_victim (
        .clk(aclk), .rst_n(aresetn),
        .rsv_valid, .rsv_idx, .rsv_line, .rsv_set, .rsv_way,
        .vic_busy_o(vic_busy), .vic_copied_o(vic_copied), .vic_rd_e_o(vic_rd_e), .vic_rd_n_o(vic_rd_n), .vic_cp_idle_o(vic_cp_idle), .vic_line_o(vic_line),
        .vic_set_o(vic_set), .vic_way_o(vic_way),
        .b_addr, .b_way, .b_rdata,
        .pw_valid, .pw_addr, .pw_len, .pw_size, .pw_burst, .pw_cache, .pw_prot,
        .pw_qos, .pw_region, .pw_user, .pw_take,
        .pw_wvalid, .pw_wdata, .pw_wstrb, .pw_wlast, .pw_wready, .pw_bvalid, .pw_bresp,
        .m_awid(f_awid), .m_awaddr(f_awaddr), .m_awlen(f_awlen), .m_awsize(f_awsize),
        .m_awburst(f_awburst), .m_awlock(f_awlock), .m_awcache(f_awcache),
        .m_awprot(f_awprot), .m_awqos(f_awqos), .m_awregion(f_awregion),
        .m_awuser(f_awuser), .m_awvalid(f_awvalid), .m_awready(f_awready),
        .m_wdata(f_wdata), .m_wstrb(f_wstrb), .m_wlast(f_wlast), .m_wuser(f_wuser),
        .m_wvalid(f_wvalid), .m_wready(f_wready),
        .m_bid(f_bid), .m_bresp(f_bresp), .m_bvalid(f_bvalid), .m_bready(f_bready),
        .ev_drain_o(ev_drain), .ev_vict_err_o(ev_vict_err), .ev_line_o(ev_vic_line),
        .ev_bresp_o(ev_vic_bresp),
        .ev_aw_o(ev_mem_wr)
    );

    axi4_master_rd #(
        .AXI_ID_WIDTH(IW), .AXI_ADDR_WIDTH(AW), .AXI_DATA_WIDTH(DW), .AXI_USER_WIDTH(UW)
    ) u_mrd (
        .aclk, .aresetn,
        .fub_axi_arid(f_arid), .fub_axi_araddr(f_araddr), .fub_axi_arlen(f_arlen),
        .fub_axi_arsize(f_arsize), .fub_axi_arburst(f_arburst), .fub_axi_arlock(f_arlock),
        .fub_axi_arcache(f_arcache), .fub_axi_arprot(f_arprot), .fub_axi_arqos(f_arqos),
        .fub_axi_arregion(f_arregion), .fub_axi_aruser(f_aruser),
        .fub_axi_arvalid(f_arvalid), .fub_axi_arready(f_arready),
        .fub_axi_rid(f_rid), .fub_axi_rdata(f_rdata), .fub_axi_rresp(f_rresp),
        .fub_axi_rlast(f_rlast), .fub_axi_ruser(), .fub_axi_rvalid(f_rvalid),
        .fub_axi_rready(f_rready),
        .m_axi_arid, .m_axi_araddr, .m_axi_arlen, .m_axi_arsize, .m_axi_arburst,
        .m_axi_arlock, .m_axi_arcache, .m_axi_arprot, .m_axi_arqos, .m_axi_arregion,
        .m_axi_aruser, .m_axi_arvalid, .m_axi_arready,
        .m_axi_rid, .m_axi_rdata, .m_axi_rresp, .m_axi_rlast, .m_axi_ruser,
        .m_axi_rvalid, .m_axi_rready,
        .busy()
    );

    axi4_master_wr #(
        .AXI_ID_WIDTH(IW), .AXI_ADDR_WIDTH(AW), .AXI_DATA_WIDTH(DW), .AXI_USER_WIDTH(UW)
    ) u_mwr (
        .aclk, .aresetn,
        .fub_axi_awid(f_awid), .fub_axi_awaddr(f_awaddr), .fub_axi_awlen(f_awlen),
        .fub_axi_awsize(f_awsize), .fub_axi_awburst(f_awburst), .fub_axi_awlock(f_awlock),
        .fub_axi_awcache(f_awcache), .fub_axi_awprot(f_awprot), .fub_axi_awqos(f_awqos),
        .fub_axi_awregion(f_awregion), .fub_axi_awuser(f_awuser),
        .fub_axi_awvalid(f_awvalid), .fub_axi_awready(f_awready),
        .fub_axi_wdata(f_wdata), .fub_axi_wstrb(f_wstrb), .fub_axi_wlast(f_wlast),
        .fub_axi_wuser(f_wuser), .fub_axi_wvalid(f_wvalid), .fub_axi_wready(f_wready),
        .fub_axi_bid(f_bid), .fub_axi_bresp(f_bresp), .fub_axi_buser(),
        .fub_axi_bvalid(f_bvalid), .fub_axi_bready(f_bready),
        .m_axi_awid, .m_axi_awaddr, .m_axi_awlen, .m_axi_awsize, .m_axi_awburst,
        .m_axi_awlock, .m_axi_awcache, .m_axi_awprot, .m_axi_awqos, .m_axi_awregion,
        .m_axi_awuser, .m_axi_awvalid, .m_axi_awready,
        .m_axi_wdata, .m_axi_wstrb, .m_axi_wlast, .m_axi_wuser, .m_axi_wvalid, .m_axi_wready,
        .m_axi_bid, .m_axi_bresp, .m_axi_buser, .m_axi_bvalid, .m_axi_bready,
        .busy()
    );

    basalt_counters #(.M(M)) u_cnt (
        .clk(aclk), .rst_n(aresetn), .clear_i(cnt_clear),
        .ev_rd_hit_i(ev_rd_hit), .ev_rd_miss_i(ev_rd_miss), .ev_wr_alloc_i(ev_wr_alloc),
        .ev_wr_hit_i(ev_wr_hit), .ev_wr_merge_i(ev_wr_merge), .ev_pass_rd_i(ev_pass_rd),
        .ev_pass_wr_i(ev_pass_wr), .ev_evict_i(ev_evict), .ev_mem_rd_i(ev_mem_rd),
        .ev_mem_wr_i(ev_mem_wr), .ev_mshr_full_i(ev_mshr_full),
        .ev_vict_full_i(ev_vict_full), .ev_fallback_i(ev_fallback),
        .ev_vict_err_i(ev_vict_err), .mshr_busy_i(mshr_busy),
        .cnt_rd_hit, .cnt_rd_miss, .cnt_wr_alloc, .cnt_wr_hit, .cnt_wr_merge,
        .cnt_pass_rd, .cnt_pass_wr, .cnt_evict_dev, .cnt_mem_rd, .cnt_mem_wr,
        .cnt_mshr_full, .cnt_vict_full, .cnt_repl_fallback, .cnt_vict_err,
        .cnt_mshr_occ_sum, .cnt_mshr_occ_max
    );

    basalt_monlite #(
        .ADDR_WIDTH(AW), .USE_MONITOR(USE_MONITOR != 0), .OUT_DEPTH(MON_OUT_DEPTH)
    ) u_mon (
        .clk(aclk), .rst_n(aresetn),
        .evt_rd_hit_i(ev_rd_hit), .evt_rd_miss_i(ev_rd_miss), .evt_wr_alloc_i(ev_wr_alloc),
        .evt_wr_hit_i(ev_wr_hit | ev_wr_merge), .evt_pass_i(ev_pass_rd | ev_pass_wr),
        .evt_evict_i(ev_evict), .evt_mshr_full_i(ev_mshr_full), .evt_vict_full_i(ev_vict_full),
        .evt_line_i(ev_line), .evt_aux_i(ev_aux), .evt_whole_i(ev_whole),
        .evt_write_i(ev_write), .evt_ep_i(ev_ep), .evt_dirty_i(ev_dirty),
        .evt_fill_i(ev_fill), .evt_fill_line_i(ev_fill_line), .evt_fill_id_i(ev_fill_id),
        .evt_drain_i(ev_drain), .evt_vict_err_i(ev_vict_err),
        .evt_vic_line_i(ev_vic_line), .evt_vic_bresp_i(ev_vic_bresp),
        .cfg_mon_enable(mon_cfg_enable), .cfg_perf_enable(mon_cfg_perf_enable),
        .cfg_error_enable(mon_cfg_error_enable), .cfg_pkt_mask(mon_cfg_pkt_mask),
        .cfg_perf_mask(mon_cfg_perf_mask), .cfg_error_mask(mon_cfg_error_mask),
        .cfg_addr_win_enable(mon_cfg_addr_win_enable), .cfg_addr_win_low(mon_cfg_addr_win_low),
        .cfg_addr_win_high(mon_cfg_addr_win_high),
        .i_mon_time(i_mon_time),
        .monbus_valid(mon_valid), .monbus_ready(mon_ready),
        .monbus_packet(mon_packet), .monbus_timestamp(mon_timestamp),
        .dropped_count(mon_dropped)
    );

    /* verilator lint_off UNUSEDSIGNAL */
    wire w_unused = ev_r_last;
    /* verilator lint_on UNUSEDSIGNAL */

endmodule : basalt_top

// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: gabbro_ext_client
// Purpose: basalt TASK-002, the Genesys2 rig: basalt between gabbro's
//          characterization engines and the gabbro DDR3 controller, with a
//          bypass. gabbro_char_top builds this module when GABBRO_EXT_CLIENT
//          is defined, at the harness's EXT_AXI insertion point, with gabbro's
//          obs_apb window (0x0009_0000) for its registers.
//
//          The client itself is rig (b)'s granite_ext_client, used by
//          reference and unchanged: it is controller-neutral (an AXI4 slave
//          from the engines, an AXI4 master to the controller, an APB register
//          window), so the register map, the bypass, the quiet-switch rule,
//          basalt's counters and its MonBus observer -> group -> tally are
//          identical on both rigs and the host libraries carry over. This
//          wrapper only gives gabbro's top the name its hook instantiates.
//
// Documentation: projects/fpga-systems/Genesys2/cache-ip/basalt/README.md
//                (registers: projects/fpga-systems/NexysA7/cache-ip/basalt/
//                rtl/granite_ext_client.sv)
// Subsystem: fpga-systems / cache-ip
//
// Created: 2026-12-05
//
// Parameters:
//   - AXI_DATA_WIDTH: the harness's engine / host AXI width. 64 on this rig:
//     basalt elaborates only at BUS_WIDTH 64 (basalt MAS 6.1).
//   - AXI_ID_WIDTH / AXI_USER_WIDTH: the harness defaults (8 / 8).
//   - BASALT_CACHE_KB / BASALT_WAYS / BASALT_MSHR_COUNT / BASALT_VICTIM_DEPTH /
//     BASALT_WR_SLOTS: basalt's geometry, handed to granite_ext_client.
//     gabbro's harness instantiates this module with no parameters, so the
//     build sets them as defines of the same names (create_project.tcl, from
//     the BASALT_* make variables). Without a define each takes this rig's
//     default below: basalt_top's own, except
//       - the victim buffer, 8 (TASK-002 perf pass, 2026-12-06: 4 made
//         over-capacity write passes 13-19% faster for +97 LUTs; TASK-004,
//         2026-12-07: with the write following its victim's copy-out and the
//         pipelined drain sequencer, 8 entries cover DRAM's write response
//         and over-capacity passes reach 8.12 cycles a line);
//       - 3 write slots (TASK-003: write passes reach the W channel's 8
//         cycles a line where the region fits, -27..-29% over capacity, for
//         +492 LUTs; a fourth slot adds only 1-3%).
//   - BASALT_SPEC_EN: basalt's speculative memory AR (basalt TASK-006),
//     default 1 (built; TASK-006 closed with it on); CTRL.spec_mode
//     selects it at run time (reset 1, predicted).
//     The sim gate builds the same. The client's GEOM and GEOM2 registers
//     (0x40, 0x44) report what was built.

`timescale 1ns / 1ps

`ifndef BASALT_CACHE_KB
`define BASALT_CACHE_KB 128
`endif
`ifndef BASALT_WAYS
`define BASALT_WAYS 8
`endif
`ifndef BASALT_MSHR_COUNT
`define BASALT_MSHR_COUNT 8
`endif
`ifndef BASALT_VICTIM_DEPTH
`define BASALT_VICTIM_DEPTH 8
`endif
`ifndef BASALT_WR_SLOTS
`define BASALT_WR_SLOTS 3
`endif
`ifndef BASALT_SPEC_EN
`define BASALT_SPEC_EN 1
`endif

module gabbro_ext_client #(
    parameter int AXI_DATA_WIDTH = 64,
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_USER_WIDTH = 8,
    parameter int IW             = AXI_ID_WIDTH,
    parameter int UW             = AXI_USER_WIDTH,
    parameter int DW             = AXI_DATA_WIDTH,
    parameter int BASALT_CACHE_KB     = `BASALT_CACHE_KB,
    parameter int BASALT_WAYS         = `BASALT_WAYS,
    parameter int BASALT_MSHR_COUNT   = `BASALT_MSHR_COUNT,
    parameter int BASALT_VICTIM_DEPTH = `BASALT_VICTIM_DEPTH,
    parameter int BASALT_WR_SLOTS     = `BASALT_WR_SLOTS,
    parameter int BASALT_SPEC_EN      = `BASALT_SPEC_EN
) (
    input  logic           aclk,
    input  logic           aresetn,
    // the engines (gabbro_char_macro m_eng_axi_*)
    input  logic [IW-1:0]  s_eng_axi_awid,
    input  logic [32-1:0]  s_eng_axi_awaddr,
    input  logic [8-1:0]   s_eng_axi_awlen,
    input  logic [3-1:0]   s_eng_axi_awsize,
    input  logic [2-1:0]   s_eng_axi_awburst,
    input  logic           s_eng_axi_awlock,
    input  logic [4-1:0]   s_eng_axi_awcache,
    input  logic [3-1:0]   s_eng_axi_awprot,
    input  logic [4-1:0]   s_eng_axi_awqos,
    input  logic [4-1:0]   s_eng_axi_awregion,
    input  logic [UW-1:0]  s_eng_axi_awuser,
    input  logic           s_eng_axi_awvalid,
    output logic           s_eng_axi_awready,
    input  logic [DW-1:0]  s_eng_axi_wdata,
    input  logic [DW/8-1:0] s_eng_axi_wstrb,
    input  logic           s_eng_axi_wlast,
    input  logic [UW-1:0]  s_eng_axi_wuser,
    input  logic           s_eng_axi_wvalid,
    output logic           s_eng_axi_wready,
    output logic [IW-1:0]  s_eng_axi_bid,
    output logic [2-1:0]   s_eng_axi_bresp,
    output logic [UW-1:0]  s_eng_axi_buser,
    output logic           s_eng_axi_bvalid,
    input  logic           s_eng_axi_bready,
    input  logic [IW-1:0]  s_eng_axi_arid,
    input  logic [32-1:0]  s_eng_axi_araddr,
    input  logic [8-1:0]   s_eng_axi_arlen,
    input  logic [3-1:0]   s_eng_axi_arsize,
    input  logic [2-1:0]   s_eng_axi_arburst,
    input  logic           s_eng_axi_arlock,
    input  logic [4-1:0]   s_eng_axi_arcache,
    input  logic [3-1:0]   s_eng_axi_arprot,
    input  logic [4-1:0]   s_eng_axi_arqos,
    input  logic [4-1:0]   s_eng_axi_arregion,
    input  logic [UW-1:0]  s_eng_axi_aruser,
    input  logic           s_eng_axi_arvalid,
    output logic           s_eng_axi_arready,
    output logic [IW-1:0]  s_eng_axi_rid,
    output logic [DW-1:0]  s_eng_axi_rdata,
    output logic [2-1:0]   s_eng_axi_rresp,
    output logic           s_eng_axi_rlast,
    output logic [UW-1:0]  s_eng_axi_ruser,
    output logic           s_eng_axi_rvalid,
    input  logic           s_eng_axi_rready,
    // the controller (gabbro_char_macro s_ext_axi_*, 64-bit; gabbro_top_geared
    // gears it to the 256-bit DFI word)
    output logic [IW-1:0]  m_ctl_axi_awid,
    output logic [32-1:0]  m_ctl_axi_awaddr,
    output logic [8-1:0]   m_ctl_axi_awlen,
    output logic [3-1:0]   m_ctl_axi_awsize,
    output logic [2-1:0]   m_ctl_axi_awburst,
    output logic           m_ctl_axi_awlock,
    output logic [4-1:0]   m_ctl_axi_awcache,
    output logic [3-1:0]   m_ctl_axi_awprot,
    output logic [4-1:0]   m_ctl_axi_awqos,
    output logic [4-1:0]   m_ctl_axi_awregion,
    output logic [UW-1:0]  m_ctl_axi_awuser,
    output logic           m_ctl_axi_awvalid,
    input  logic           m_ctl_axi_awready,
    output logic [DW-1:0]  m_ctl_axi_wdata,
    output logic [DW/8-1:0] m_ctl_axi_wstrb,
    output logic           m_ctl_axi_wlast,
    output logic [UW-1:0]  m_ctl_axi_wuser,
    output logic           m_ctl_axi_wvalid,
    input  logic           m_ctl_axi_wready,
    input  logic [IW-1:0]  m_ctl_axi_bid,
    input  logic [2-1:0]   m_ctl_axi_bresp,
    input  logic [UW-1:0]  m_ctl_axi_buser,
    input  logic           m_ctl_axi_bvalid,
    output logic           m_ctl_axi_bready,
    output logic [IW-1:0]  m_ctl_axi_arid,
    output logic [32-1:0]  m_ctl_axi_araddr,
    output logic [8-1:0]   m_ctl_axi_arlen,
    output logic [3-1:0]   m_ctl_axi_arsize,
    output logic [2-1:0]   m_ctl_axi_arburst,
    output logic           m_ctl_axi_arlock,
    output logic [4-1:0]   m_ctl_axi_arcache,
    output logic [3-1:0]   m_ctl_axi_arprot,
    output logic [4-1:0]   m_ctl_axi_arqos,
    output logic [4-1:0]   m_ctl_axi_arregion,
    output logic [UW-1:0]  m_ctl_axi_aruser,
    output logic           m_ctl_axi_arvalid,
    input  logic           m_ctl_axi_arready,
    input  logic [IW-1:0]  m_ctl_axi_rid,
    input  logic [DW-1:0]  m_ctl_axi_rdata,
    input  logic [2-1:0]   m_ctl_axi_rresp,
    input  logic           m_ctl_axi_rlast,
    input  logic [UW-1:0]  m_ctl_axi_ruser,
    input  logic           m_ctl_axi_rvalid,
    output logic           m_ctl_axi_rready,
    // registers: gabbro's obs_apb window (0x0009_0000, 4 KB)
    input  logic           s_apb_psel,
    input  logic           s_apb_penable,
    input  logic [31:0]    s_apb_paddr,
    input  logic           s_apb_pwrite,
    input  logic [31:0]    s_apb_pwdata,
    input  logic [3:0]     s_apb_pstrb,
    input  logic [2:0]     s_apb_pprot,
    output logic [31:0]    s_apb_prdata,
    output logic           s_apb_pready,
    output logic           s_apb_pslverr
);

    granite_ext_client #(
        .AXI_DATA_WIDTH (AXI_DATA_WIDTH),
        .AXI_ID_WIDTH   (AXI_ID_WIDTH),
        .AXI_USER_WIDTH (AXI_USER_WIDTH),
        .BASALT_CACHE_KB     (BASALT_CACHE_KB),
        .BASALT_WAYS         (BASALT_WAYS),
        .BASALT_MSHR_COUNT   (BASALT_MSHR_COUNT),
        .BASALT_VICTIM_DEPTH (BASALT_VICTIM_DEPTH),
        .BASALT_WR_SLOTS     (BASALT_WR_SLOTS),
        .BASALT_SPEC_EN      (BASALT_SPEC_EN)
    ) u_client (.*);

endmodule : gabbro_ext_client

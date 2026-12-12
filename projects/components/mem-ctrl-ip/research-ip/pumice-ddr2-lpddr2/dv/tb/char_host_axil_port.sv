// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: uart_axil_bridge (TB-ONLY host port; replaces the UART bridge in the
//         ddr2_char harness for the pumice component perf suite)
// Description:
//   Same name and ports as projects/components/utility-ip/converters'
//   uart_axil_bridge, so ddr2_char_harness elaborates UNCHANGED around it.
//   Instead of deserializing an ASCII W/R byte stream from i_uart_rx it
//   exposes the harness's AXIL host bus as plain TB variables (tb_m_axil_*),
//   which the RDS-DV AXIL4 master BFM drives (dv/tbclasses/pumice_char_perf_host.py).
//   The UART only ever carried those AXIL transactions; the generators,
//   harness_csr timers and the controller are the board's own RTL.
//   Used ONLY by dv/tests/perf (the sources are swapped in Python, never in a
//   synthesis or harness filelist).
// Parameters:
//   - AXIL_ADDR_WIDTH / AXIL_DATA_WIDTH: as the real bridge (32 / 32)
//   - CLKS_PER_BIT, SKID_DEPTH_*: accepted for port/param compatibility, unused
// Notes:
//   - o_uart_tx idles high; i_uart_rx is ignored.
//   - tb_m_axil_* carry `verilator public_flat_rw` so the BFM can drive and
//     sample them through VPI.

module uart_axil_bridge #(
    parameter int AXIL_ADDR_WIDTH = 32,
    parameter int AXIL_DATA_WIDTH = 32,
    parameter int CLKS_PER_BIT    = 868,
    parameter int SKID_DEPTH_AR   = 2,
    parameter int SKID_DEPTH_R    = 4,
    parameter int SKID_DEPTH_AW   = 2,
    parameter int SKID_DEPTH_W    = 4,
    parameter int SKID_DEPTH_B    = 2
) (
    input  logic                         aclk,
    input  logic                         aresetn,

    input  logic                         i_uart_rx,
    output logic                         o_uart_tx,

    output logic [AXIL_ADDR_WIDTH-1:0]   m_axil_awaddr,
    output logic [2:0]                   m_axil_awprot,
    output logic                         m_axil_awvalid,
    input  logic                         m_axil_awready,

    output logic [AXIL_DATA_WIDTH-1:0]   m_axil_wdata,
    output logic [AXIL_DATA_WIDTH/8-1:0] m_axil_wstrb,
    output logic                         m_axil_wvalid,
    input  logic                         m_axil_wready,

    input  logic [1:0]                   m_axil_bresp,
    input  logic                         m_axil_bvalid,
    output logic                         m_axil_bready,

    output logic [AXIL_ADDR_WIDTH-1:0]   m_axil_araddr,
    output logic [2:0]                   m_axil_arprot,
    output logic                         m_axil_arvalid,
    input  logic                         m_axil_arready,

    input  logic [AXIL_DATA_WIDTH-1:0]   m_axil_rdata,
    input  logic [1:0]                   m_axil_rresp,
    input  logic                         m_axil_rvalid,
    output logic                         m_axil_rready
);

    // ---- BFM-driven (master side) ----
    logic [AXIL_ADDR_WIDTH-1:0]   tb_m_axil_awaddr   /*verilator public_flat_rw*/;
    logic [2:0]                   tb_m_axil_awprot   /*verilator public_flat_rw*/;
    logic                         tb_m_axil_awvalid  /*verilator public_flat_rw*/;
    logic [AXIL_DATA_WIDTH-1:0]   tb_m_axil_wdata    /*verilator public_flat_rw*/;
    logic [AXIL_DATA_WIDTH/8-1:0] tb_m_axil_wstrb    /*verilator public_flat_rw*/;
    logic                         tb_m_axil_wvalid   /*verilator public_flat_rw*/;
    logic                         tb_m_axil_bready   /*verilator public_flat_rw*/;
    logic [AXIL_ADDR_WIDTH-1:0]   tb_m_axil_araddr   /*verilator public_flat_rw*/;
    logic [2:0]                   tb_m_axil_arprot   /*verilator public_flat_rw*/;
    logic                         tb_m_axil_arvalid  /*verilator public_flat_rw*/;
    logic                         tb_m_axil_rready   /*verilator public_flat_rw*/;

    // ---- BFM-sampled (slave side) ----
    logic                         tb_m_axil_awready  /*verilator public_flat_rw*/;
    logic                         tb_m_axil_wready   /*verilator public_flat_rw*/;
    logic [1:0]                   tb_m_axil_bresp    /*verilator public_flat_rw*/;
    logic                         tb_m_axil_bvalid   /*verilator public_flat_rw*/;
    logic                         tb_m_axil_arready  /*verilator public_flat_rw*/;
    logic [AXIL_DATA_WIDTH-1:0]   tb_m_axil_rdata    /*verilator public_flat_rw*/;
    logic [1:0]                   tb_m_axil_rresp    /*verilator public_flat_rw*/;
    logic                         tb_m_axil_rvalid   /*verilator public_flat_rw*/;

    assign m_axil_awaddr  = tb_m_axil_awaddr;
    assign m_axil_awprot  = tb_m_axil_awprot;
    assign m_axil_awvalid = tb_m_axil_awvalid;
    assign m_axil_wdata   = tb_m_axil_wdata;
    assign m_axil_wstrb   = tb_m_axil_wstrb;
    assign m_axil_wvalid  = tb_m_axil_wvalid;
    assign m_axil_bready  = tb_m_axil_bready;
    assign m_axil_araddr  = tb_m_axil_araddr;
    assign m_axil_arprot  = tb_m_axil_arprot;
    assign m_axil_arvalid = tb_m_axil_arvalid;
    assign m_axil_rready  = tb_m_axil_rready;

    assign tb_m_axil_awready = m_axil_awready;
    assign tb_m_axil_wready  = m_axil_wready;
    assign tb_m_axil_bresp   = m_axil_bresp;
    assign tb_m_axil_bvalid  = m_axil_bvalid;
    assign tb_m_axil_arready = m_axil_arready;
    assign tb_m_axil_rdata   = m_axil_rdata;
    assign tb_m_axil_rresp   = m_axil_rresp;
    assign tb_m_axil_rvalid  = m_axil_rvalid;

    assign o_uart_tx = 1'b1;

    wire unused = |{aclk, aresetn, i_uart_rx};

endmodule : uart_axil_bridge

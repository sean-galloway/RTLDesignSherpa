// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: l1_snoop_resp
// Purpose:
//   ACE-shaped snoop responder for the cache-ip shared MESI L1. Wraps the house
//   axi4ace_snoop_slave transport, translates the 4-bit IHI0022 ACSNOOP
//   to amber's internal 3-bit snoop encoding, and sequences CR / CD per
//   the MAS SR FSM. Inside l1_core the snoop is bus-agnostic; only
//   this module speaks ACE.
//
// Documentation: projects/components/cache-ip/amber-mesi-l1/docs/amber_mas/ch02_blocks/07_amber_snoop_resp.md
// Subsystem: amber
//
// Author: sean galloway
// Created: 2026-10-06

`timescale 1ns / 1ps

`include "reset_defs.svh"

//==============================================================================
// Module: l1_snoop_resp
//==============================================================================
// Description:
//   One closed snoop response at a time (MAS ch02_blocks/07):
//
//     SR_IDLE   : AC request accepted from the transport; snoop type
//                 translated; request raised to l1_control.
//     SR_LOOKUP : waiting for l1_control (ctrl_snoop_ready); CRRESP is
//                 latched at the handshake.
//     SR_DATA   : CRRESP.DataTransfer set: CD beats pass through from
//                 control until the last beat is accepted.
//     SR_RESP   : CR presented (only after the final CD beat -- IHI0022
//                 and the family onyx-D4 convention); back to IDLE on the
//                 CR handshake.
//
//   ACSNOOP translation (IHI0022H.c Table D3-19 4-bit -> amber 3-bit):
//     0x0 ReadOnce           -> 3'b001   0x8 CleanShared  -> 3'b011
//     0x1 ReadShared         -> 3'b000   0x9 CleanInvalid -> 3'b100
//     0x2 ReadClean          -> 3'b000   0xD MakeInvalid  -> 3'b101
//     0x3 ReadNotSharedDirty -> 3'b000
//     0x7 ReadUnique         -> 3'b010
//     0xE DVM Complete       -> 3'b110 (AMBER_SNOOP_DVM: CRRESP 0, line
//     0xF DVM Message        -> 3'b110  left as it is; the L1 has no DVM)
//     anything else          -> 3'b111 (reserved; kmap safe default: no
//                               data, next Invalid)
//   ReadClean and ReadNotSharedDirty answer as ReadShared (common-ip
//   BUG-003 ruling): the line state and CRRESP follow the ReadShared row.
//   MakeInvalid was 0xC (reserved) before BUG-003; IHI0022 gives 0b1101.
//
//   The 5-bit CRRESP wire order is IHI0022: {WU[4], IS[3], PD[2], Err[1],
//   DT[0]} -- the same order l1_pkg.amber_snoop_crresp produces and
//   the cocotb-framework CRRESPBit enum defines.
//
//------------------------------------------------------------------------------
// Parameters:
//------------------------------------------------------------------------------
//   ADDR_WIDTH / DATA_WIDTH / LINE_BYTES: geometry; DATA_WIDTH is the CD
//     beat width and LINE_BYTES fixes the beat count the control side
//     supplies (this module forwards control's cdlast; it does not count
//     beats itself -- MAS ch02_blocks/07).
//   ADDR_AT_IDLE: 0 (default) presents the AC address/type to control in
//     the accept cycle only; 1 presents them for every SR_IDLE cycle, so
//     the address mux selects on r_state rather than on the accept (amber;
//     legal only for a controller that reads them under ctrl_snoop_req).
//
//------------------------------------------------------------------------------
// Related Modules:
//------------------------------------------------------------------------------
//   - Wraps: axi4ace_snoop_slave (rtl/amba/ace) -- skid-buffered transport
//   - Sequencing input: l1_control (ctrl_* handshake, stubbed in DV)
//   - Decode authority: l1_pkg Table 3.0 functions (in control)
//
//------------------------------------------------------------------------------
// Test:
//------------------------------------------------------------------------------
//   Location: projects/components/cache-ip/amber-mesi-l1/dv/tests/fub/test_amber_snoop_resp.py
//   Run: pytest projects/components/cache-ip/amber-mesi-l1/dv/tests/fub/test_amber_snoop_resp.py -v
//
//==============================================================================

module l1_snoop_resp
    import l1_pkg::*;
#(
    parameter int ADDR_WIDTH = AMBER_ADDR_WIDTH,
    parameter int DATA_WIDTH = AMBER_BUS_WIDTH,
    parameter int LINE_BYTES = AMBER_LINE_BYTES,
    // ADDR_AT_IDLE (amber, peregrine TASK-006 / amber TASK-007, 75 MHz):
    // 0 presents the AC address to the controller only in the accept
    // cycle (r_snoop_addr otherwise, the classic contract every jet-family
    // controller is built against). 1 presents the transport's AC address
    // throughout SR_IDLE, so the address mux selects on r_state instead of
    // on the accept -- the accept depends on ctrl_snoop_safe, a function
    // of the controller's state, and selecting on it put that whole loop
    // in front of the port-B tag LUTRAM address. Only for a controller
    // that reads the snoop address only under ctrl_snoop_req (l1_control
    // does: it latches sn_addr_q at the grant and serves from that).
    parameter bit ADDR_AT_IDLE = 1'b0
)(
    input  logic                    aclk,
    input  logic                    aresetn,

    // ACE snoop slave external side
    input  logic [ADDR_WIDTH-1:0]   m_axi_acaddr,
    input  logic [3:0]              m_axi_acsnoop,
    input  logic [2:0]              m_axi_acprot,
    input  logic                    m_axi_acvalid,
    output logic                    m_axi_acready,
    output logic [4:0]              m_axi_crresp,
    output logic                    m_axi_crvalid,
    input  logic                    m_axi_crready,
    output logic [DATA_WIDTH-1:0]   m_axi_cddata,
    output logic                    m_axi_cdlast,
    output logic                    m_axi_cdvalid,
    input  logic                    m_axi_cdready,

    // Core-facing handshake (l1_control)
    output logic                    ctrl_snoop_req,
    output logic [ADDR_WIDTH-1:0]   ctrl_snoop_addr,
    output logic [2:0]              ctrl_snoop_type,
    input  logic                    ctrl_snoop_ready,
    input  logic                    ctrl_snoop_safe,
    input  logic [4:0]              ctrl_crresp,
    input  logic [DATA_WIDTH-1:0]   ctrl_cddata,
    input  logic                    ctrl_cdlast,
    input  logic                    ctrl_cdvalid,
    output logic                    ctrl_cdready
);

    // ------------------------------------------------------------------
    // Transport: skid-buffered AC/CR/CD between the ACE pins and the FSM
    // ------------------------------------------------------------------
    logic [ADDR_WIDTH-1:0] fub_acaddr;
    logic [3:0]            fub_acsnoop;
    logic [2:0]            fub_acprot;
    logic                  fub_acvalid;
    logic                  fub_acready;
    logic [4:0]            fub_crresp;
    logic                  fub_crvalid;
    logic                  fub_crready;
    logic [DATA_WIDTH-1:0] fub_cddata;
    logic                  fub_cdlast;
    logic                  fub_cdvalid;
    logic                  fub_cdready;
    logic                  w_busy;

    // SKID_DEPTH_AC is pinned, not left to the default, because the commit
    // window depends on it (amber TASK-009). The hold starts at l1_fill's
    // F_DONE, which is RLAST at the pins + the R skid (1 cycle) + 1. ACE lets
    // the interconnect snoop the line once RACK goes out, one cycle after
    // RLAST (IHI0022E C6). The registered AC skid brings that snoop to
    // l1_control in the F_DONE cycle at the earliest, where ctrl_fill_done
    // holds it. A pass-through AC skid (DEPTH 0), or an extra register on the
    // R path, would let it in one cycle early and take the line.
    axi4ace_snoop_slave #(
        .SKID_DEPTH_AC (2),
        .ADDR_WIDTH    (ADDR_WIDTH),
        .DATA_WIDTH    (DATA_WIDTH)
    ) u_transport (
        .aclk           (aclk),
        .aresetn        (aresetn),
        .m_axi_acaddr   (m_axi_acaddr),
        .m_axi_acsnoop  (m_axi_acsnoop),
        .m_axi_acprot   (m_axi_acprot),
        .m_axi_acvalid  (m_axi_acvalid),
        .m_axi_acready  (m_axi_acready),
        .m_axi_crresp   (m_axi_crresp),
        .m_axi_crvalid  (m_axi_crvalid),
        .m_axi_crready  (m_axi_crready),
        .m_axi_cddata   (m_axi_cddata),
        .m_axi_cdlast   (m_axi_cdlast),
        .m_axi_cdvalid  (m_axi_cdvalid),
        .m_axi_cdready  (m_axi_cdready),
        .fub_acaddr     (fub_acaddr),
        .fub_acsnoop    (fub_acsnoop),
        .fub_acprot     (fub_acprot),
        .fub_acvalid    (fub_acvalid),
        .fub_acready    (fub_acready),
        .fub_crresp     (fub_crresp),
        .fub_crvalid    (fub_crvalid),
        .fub_crready    (fub_crready),
        .fub_cddata     (fub_cddata),
        .fub_cdlast     (fub_cdlast),
        .fub_cdvalid    (fub_cdvalid),
        .fub_cdready    (fub_cdready),
        .busy           (w_busy)
    );

    // ------------------------------------------------------------------
    // ACSNOOP translation: IHI0022 4-bit -> amber internal 3-bit
    // ------------------------------------------------------------------
    logic [2:0] w_snoop_type;
    always_comb begin
        case (fub_acsnoop)
            4'h0:    w_snoop_type = AMBER_SNOOP_READ_ONCE;      // ReadOnce
            4'h1:    w_snoop_type = AMBER_SNOOP_READ_SHARED;    // ReadShared
            4'h2:    w_snoop_type = AMBER_SNOOP_READ_SHARED;    // ReadClean (as ReadShared)
            4'h3:    w_snoop_type = AMBER_SNOOP_READ_SHARED;    // ReadNotSharedDirty (as ReadShared)
            4'h7:    w_snoop_type = AMBER_SNOOP_READ_UNIQUE;    // ReadUnique
            4'h8:    w_snoop_type = AMBER_SNOOP_CLEAN_SHARED;   // CleanShared
            4'h9:    w_snoop_type = AMBER_SNOOP_CLEAN_INVALID;  // CleanInvalid
            4'hD:    w_snoop_type = AMBER_SNOOP_MAKE_INVALID;   // MakeInvalid (0b1101)
            4'hE:    w_snoop_type = AMBER_SNOOP_DVM;            // DVM Complete: no-op answer
            4'hF:    w_snoop_type = AMBER_SNOOP_DVM;            // DVM Message: no-op answer
            default: w_snoop_type = 3'b111;  // reserved: kmap safe default
        endcase
    end

    // ------------------------------------------------------------------
    // SR sequencing FSM (MAS ch02_blocks/07)
    // ------------------------------------------------------------------
    typedef enum logic [1:0] {
        SR_IDLE   = 2'd0,
        SR_LOOKUP = 2'd1,
        SR_DATA   = 2'd2,
        SR_RESP   = 2'd3
    } sr_state_t;

    sr_state_t r_state;
    logic [4:0]              r_crresp;
    logic [ADDR_WIDTH-1:0]   r_snoop_addr;
    logic [2:0]              r_snoop_type;

    // Accept the AC only when l1_control is in a snoop-grantable state
    // (IDLE, MISS_FILL with the bypass armed / an upgrade in flight and
    // the line not yet held -- l1_control's commit window, amber TASK-009
    // -- MISS_DRAIN, or the clean-all walk's CLEAN_SCAN). The ACE snoop transport's skid buffer otherwise
    // decouples the AC handshake from the control FSM, allowing the peer
    // to enter MISS_FILL with the bypass armed before the skidded snoop
    // is granted -- a data-expecting snoop on that line then deadlocks
    // waiting for bypass data the fabric is holding. Asserting
    // ctrl_snoop_req in the acceptance cycle makes the grant atomic:
    // control sees the request, gives it priority over any pending CPU
    // transaction, and presents the grant-cycle CRRESP combinationally.
    // The FSM then steps straight to the data/response phase, so it never
    // needs ctrl_snoop_ready in a state where the peer is no longer safe.
    // ctrl_snoop_safe is independent of ctrl_snoop_req to avoid a
    // combinational loop.
    wire w_ac_accept = fub_acvalid && (r_state == SR_IDLE) && ctrl_snoop_safe;

    wire w_ac_present = ADDR_AT_IDLE ? (r_state == SR_IDLE) : w_ac_accept;

    assign ctrl_snoop_req  = w_ac_accept;
    assign ctrl_snoop_addr = w_ac_present ? fub_acaddr   : r_snoop_addr;
    assign ctrl_snoop_type = w_ac_present ? w_snoop_type : r_snoop_type;

    // FUB-side drives (combinational on state; the transport skids absorb
    // the protocol timing)
    assign fub_acready     = (r_state == SR_IDLE) && ctrl_snoop_safe;
    assign fub_crresp      = r_crresp;
    assign fub_crvalid     = (r_state == SR_RESP);
    assign fub_cddata      = ctrl_cddata;
    assign fub_cdlast      = ctrl_cdlast;
    assign fub_cdvalid     = (r_state == SR_DATA) && ctrl_cdvalid;
    assign ctrl_cdready    = (r_state == SR_DATA) && fub_cdready;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_state      <= SR_IDLE;
            r_crresp     <= '0;
            r_snoop_addr <= '0;
            r_snoop_type <= '0;
        end else begin
            unique case (r_state)
                SR_IDLE: begin
                    if (fub_acvalid && fub_acready) begin
                        r_snoop_addr <= fub_acaddr;
                        r_snoop_type <= w_snoop_type;
                        // Latch the grant-cycle CRRESP from control and
                        // move straight to the data/response phase. The
                        // grant happens in this same cycle, so control
                        // is still in a safe state and ctrl_crresp is
                        // valid for the newly accepted snoop.
                        r_crresp     <= ctrl_crresp;
                        r_state      <= ctrl_crresp[AMBER_CRRESP_DT]
                                        ? SR_DATA : SR_RESP;
                    end
                end
                SR_LOOKUP: begin
                    // Unused in the atomic grant path; kept for protocol
                    // robustness in case a future consumer re-introduces
                    // a skid-separated grant cycle.
                    if (ctrl_snoop_req && ctrl_snoop_ready) begin
                        r_crresp <= ctrl_crresp;
                        r_state  <= ctrl_crresp[AMBER_CRRESP_DT] ? SR_DATA
                                                                 : SR_RESP;
                    end
                end
                SR_DATA: begin
                    if (fub_cdvalid && fub_cdready && fub_cdlast) begin
                        r_state <= SR_RESP;
                    end
                end
                SR_RESP: begin
                    if (fub_crvalid && fub_crready) begin
                        r_state <= SR_IDLE;
                    end
                end
                default: r_state <= SR_IDLE;
            endcase
        end
    )

endmodule : l1_snoop_resp

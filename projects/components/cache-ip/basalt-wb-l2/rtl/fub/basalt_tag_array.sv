// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: basalt_tag_array
// Purpose: basalt's tag store (PRD D2, D12; MAS 2.3): {valid, dirty, tag}
//   per way, no MESI field. One registered read port (the lookup) and one
//   write port with a per-way enable (the lookup's verdict, an errored
//   fill's invalidation, the reset sweep). One block RAM per way.
//
// Documentation: projects/components/cache-ip/basalt-wb-l2/docs/basalt_mas/ch02_blocks/03_arrays.md
// Subsystem: basalt (cache-ip)
//
// Author: sean galloway
// Created: 2026-12-02
//==============================================================================
// Module: basalt_tag_array
//==============================================================================
// Parameters:
//   SETS  -- power of two, >= 2
//   WAYS  -- >= 2
//   TAG_W -- tag bits
// Notes:
//   - No reset on the array (house SRAM rule); the controller's reset
//     sweep writes valid = 0 into every set before the first lookup.
//   - Read-before-write: a read of the set written at the same edge
//     returns the OLD entry. The controller takes no pick in the cycle a
//     registered tag write lands (basalt ISSUE-004), so it never sees one.
//==============================================================================

module basalt_tag_array #(
    parameter int SETS  = 256,
    parameter int WAYS  = 8,
    parameter int TAG_W = 18,
    localparam int SET_W = $clog2(SETS),
    localparam int ENT_W = TAG_W + 2
) (
    input  logic              clk,

    // read: the entry of every way of rd_set, one cycle later
    input  logic [SET_W-1:0]  rd_set,
    output logic [WAYS-1:0]   rd_valid,
    output logic [WAYS-1:0]   rd_dirty,
    output logic [TAG_W-1:0]  rd_tag [WAYS],

    // write: the ways in wr_way_mask of wr_set take {valid, dirty, tag}
    input  logic [WAYS-1:0]   wr_way_mask,
    input  logic [SET_W-1:0]  wr_set,
    input  logic              wr_valid,
    input  logic              wr_dirty,
    input  logic [TAG_W-1:0]  wr_tag
);

    for (genvar w = 0; w < WAYS; w++) begin : gen_way
`ifdef XILINX
        (* ram_style = "block" *)
`endif
        logic [ENT_W-1:0] mem [SETS];
        logic [ENT_W-1:0] r_q;
        always_ff @(posedge clk) begin
            if (wr_way_mask[w])
                mem[wr_set] <= {wr_valid, wr_dirty, wr_tag};
            r_q <= mem[rd_set];
        end
        assign rd_valid[w] = r_q[ENT_W-1];
        assign rd_dirty[w] = r_q[ENT_W-2];
        assign rd_tag[w]   = r_q[TAG_W-1:0];
    end

endmodule : basalt_tag_array

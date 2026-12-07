// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Formal harness: the head-record CAM store (scoria TASK-013), read half --
// mc_rd_cmd_cam + mc_bank_head_records HEAD_EXACT / CAM_LOOKUP (MC_LU_ROW_HIT) / BANK_CNT,
// free inserts, free issues of live slots, a free row image.
//
// WHAT IS PROVED, every cycle, for every bank b (C_b = the CAM's schedulable
// entries of bank b NOW, from its own flops):
//   HEAD   head.vld == |C_b|>=1, and head.slot is in C_b with no older
//          member: the oldest entry of the bank, with no lag.
//   HEAD2  head2.vld == |C_b|>=2, and head2.slot is in C_b with exactly one
//          older member: the second oldest.
//   BEMPTY head.behind_empty == (|C_b| == 1), head2's == (|C_b| == 2).
//   COUNT  cnt[b] == |C_b| (a read is allocated exactly while schedulable).
//   HIT    hit.vld -> hit.slot in C_b (never a popped or stale slot), its row
//          is the open row of the record's cycle (never a miss), and no older
//          member of C_b that was ALSO a member last cycle carried the HELD
//          hit (live the cycle before that, on that cycle's open row) --
//          the oldest held row hit among the entries that stayed (pumice
//          TASK-063: the lane ranks on the held per-slot hit).
// Each is mutation-checked (see the Makefile).
//
// YOSYS-COMPATIBLE FORM: the DUT pair pre-flattened by sv2v through
// head_rec_store_fw (plain vector ports); immediate assertions.
`timescale 1ns / 1ps

module formal_head_rec_store #(
    parameter NE = 4, parameter NB = 2, parameter RW = 3, parameter CW = 2,
    parameter BKW = 1, parameter PTRW = 2, parameter CNTW = 3
) (
    input wire aclk,
    input wire aresetn
);
    (* anyseq *) reg            ins_valid_i;
    (* anyseq *) reg [BKW-1:0]  ins_bank_i;
    (* anyseq *) reg [RW-1:0]   ins_row_i;
    (* anyseq *) reg [CW-1:0]   ins_col_i;
    (* anyseq *) reg            issue_valid_i;
    (* anyseq *) reg [PTRW-1:0] issue_slot_i;
    (* anyseq *) reg [NB-1:0]   ract_i;
    (* anyseq *) reg [NB*RW-1:0] orow_i;

    wire               ins_ready_o;
    wire [NE-1:0]      valid;
    wire [NE*BKW-1:0]  bank;
    wire [NE*RW-1:0]   row;
    wire [NE*NE-1:0]   older;
    wire [NB-1:0]      h_vld, h2_vld, hr_vld, h_be, h2_be;
    wire [NB*PTRW-1:0] h_slot, h2_slot, hr_slot;
    wire [NB*CNTW-1:0] cnt;

    head_rec_store_fw #(.NE(NE), .NB(NB), .RW(RW), .CW(CW), .BKW(BKW),
                        .PTRW(PTRW), .CNTW(CNTW)) dut (
        .aclk(aclk), .aresetn(aresetn),
        .ins_valid_i(ins_valid_i), .ins_bank_i(ins_bank_i), .ins_row_i(ins_row_i),
        .ins_col_i(ins_col_i), .issue_valid_i(issue_valid_i), .issue_slot_i(issue_slot_i),
        .ract_i(ract_i), .orow_i(orow_i), .ins_ready_o(ins_ready_o),
        .valid_o(valid), .bank_o(bank), .row_o(row), .older_o(older),
        .h_vld_o(h_vld), .h2_vld_o(h2_vld), .hr_vld_o(hr_vld),
        .h_slot_o(h_slot), .h2_slot_o(h2_slot), .hr_slot_o(hr_slot),
        .h_be_o(h_be), .h2_be_o(h2_be), .cnt_o(cnt)
    );

    reg [7:0] f_past_valid = 0;
    always @(posedge aclk)
        f_past_valid <= f_past_valid + (f_past_valid < 8'hFF);
    initial assume (!aresetn);
    always @(posedge aclk) if (f_past_valid >= 2) assume (aresetn);

    // ENVIRONMENT: the scheduler issues only a live slot (mc_rd_cmd_cam's contract)
    always @(*) if (issue_valid_i) assume (valid[issue_slot_i]);

    // last cycle's view, for the hit record (formed from that cycle's row image)
    reg [NE-1:0]    p_valid, pp_valid;
    reg [NB-1:0]    p_ract,  pp_ract;
    reg [NB*RW-1:0] p_orow,  pp_orow;
    always @(posedge aclk) begin
        p_valid <= valid;
        p_ract  <= ract_i;
        p_orow  <= orow_i;
        pp_valid <= p_valid;
        pp_ract  <= p_ract;
        pp_orow  <= p_orow;
    end

    genvar gb;
    generate for (gb = 0; gb < NB; gb = gb + 1) begin : g_bank
        reg [NE-1:0]   c;        // C_b
        reg [CNTW-1:0] n;
        reg [CNTW-1:0] n_h, n_h2;
        reg            stay_older_hit;
        integer i;
        wire [PTRW-1:0] hs  = h_slot [gb*PTRW +: PTRW];
        wire [PTRW-1:0] h2s = h2_slot[gb*PTRW +: PTRW];
        wire [PTRW-1:0] hrs = hr_slot[gb*PTRW +: PTRW];
        always @(*) begin
            n = 0; n_h = 0; n_h2 = 0; stay_older_hit = 1'b0;
            for (i = 0; i < NE; i = i + 1) begin
                c[i] = valid[i] && (bank[i*BKW +: BKW] == gb);
            end
            for (i = 0; i < NE; i = i + 1) begin
                n = n + c[i];
                if (c[i] && older[i*NE + hs])  n_h  = n_h  + 1;
                if (c[i] && older[i*NE + h2s]) n_h2 = n_h2 + 1;
                if (c[i] && p_valid[i] && pp_valid[i] && older[i*NE + hrs] && pp_ract[gb]
                    && (row[i*RW +: RW] == pp_orow[gb*RW +: RW]))
                    stay_older_hit = 1'b1;
            end
        end
        always @(posedge aclk) if (f_past_valid >= 4 && aresetn && $past(aresetn) && $past(aresetn, 2)) begin
            // HEAD
            assert (h_vld[gb] == (n >= 1));
            if (h_vld[gb]) assert (c[hs] && n_h == 0);
            // HEAD2
            assert (h2_vld[gb] == (n >= 2));
            if (h2_vld[gb]) assert (c[h2s] && n_h2 == 1);
            // BEMPTY
            if (h_vld[gb])  assert (h_be[gb]  == (n == 1));
            if (h2_vld[gb]) assert (h2_be[gb] == (n == 2));
            // COUNT
            assert (cnt[gb*CNTW +: CNTW] == n);
            // HIT
            if (hr_vld[gb]) assert (c[hrs] && !stay_older_hit && p_ract[gb]
                                    && (row[hrs*RW +: RW] == p_orow[gb*RW +: RW]));
        end
        // reachability of the interesting states
        always @(posedge aclk) if (f_past_valid >= 3 && aresetn) begin
            cover (h2_vld[gb] && n >= 3);
            cover (hr_vld[gb] && h_vld[gb] && hrs != hs);
        end
    end endgenerate
endmodule

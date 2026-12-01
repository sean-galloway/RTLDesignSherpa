// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// Formal harness: mc_row_hit_track against the store it shadows
// (memory-controllers MC-033 cut 1).
//
// The tracker is composed with the REAL mc_storage_plane (its rd / wr CAMs as
// pumice builds them) so the store contract the held bit depends on -- a
// slot's bank / row change only on the cycle its load bit rises, and that
// allocation's fields are the push of the cycle before -- is the RTL's, not
// an assumption. Every storage-plane input this file does not name is left
// undriven and made free every cycle (setundef -anyseq in the .sby).
//
// The bank image is free too, with the one structural fact of mc_bank_timers
// assumed: at most two banks open a row in one cycle (two event ports).
//
// Proven, unbounded (k-induction), for EVERY slot, valid or not:
//   hit_o[e]      == q_act[bank_e] && row_e == q_open[bank_e]   (registered image:
//                                                                  the arbiter's r_bank_*)
//   hit_next_o[e] == act[bank_e]   && row_e == open[bank_e]     (live image:
//                                                                  the plane's demand)

`timescale 1ns / 1ps

module formal_row_hit_track #(
    parameter int  NE    = 4,
    parameter int  NB    = 4,
    parameter int  RW    = 3,
    parameter int  CW    = 3,
    parameter int  IW    = 2,
    parameter int  DW    = 8,
    parameter int  BEATS = 2,
    parameter bit  RD_MERGE = 1'b0,
    parameter int  BKW   = $clog2(NB)
) (
    input logic clk
);
    // ---- reset: low in the first cycle, high after -------------------------
    logic rst_n;
    initial assume (!rst_n);
    logic r_past_valid = 1'b0;
    always_ff @(posedge clk) r_past_valid <= 1'b1;
    logic r_past2 = 1'b0;   // the first post-reset cycle compares against reset
    always_ff @(posedge clk) r_past2 <= r_past_valid;
    always_comb if (r_past_valid) assume (rst_n);

    // ---- free stimulus shared by the store and the tracker ----------------
    (* anyseq *) logic [BKW-1:0] aw_bank, ar_bank;
    (* anyseq *) logic [RW-1:0]  aw_row,  ar_row;
    (* anyseq *) logic [NB-1:0]          act;
    (* anyseq *) logic [NB-1:0][RW-1:0]  open;

    // the registered image, exactly as mc_cmd_arb_frfcfs keeps it
    logic [NB-1:0]         q_act;
    logic [NB-1:0][RW-1:0] q_open;
    always_ff @(posedge clk or negedge rst_n)
        if (!rst_n) begin q_act <= '0; q_open <= '0; end
        else        begin q_act <= act; q_open <= open; end

    // mc_bank_timers: <= 2 banks open a row a cycle
    logic [NB-1:0] w_ev;
    always_comb
        for (int b = 0; b < NB; b++)
            w_ev[b] = act[b] && (!q_act[b] || (open[b] != q_open[b]));
    always_comb if (rst_n) assume ($countones(w_ev) <= 2);

    // ---- the store ---------------------------------------------------------
    // The arbiter's side of the contract (mc_cmd_arb_frfcfs): it issues a
    // read only from a slot rd_sch_valid names, and commits a write only from
    // a slot wr_sch_valid names. Free otherwise.
    localparam int PTRW = $clog2(NE);
    (* anyseq *) logic            rd_iss_v, wr_cmt_v;
    (* anyseq *) logic [PTRW-1:0] rd_iss_slot, wr_cmt_slot;
    logic [NE-1:0]     wr_sch_valid, wr_sch_pend, rd_sch_valid;
    logic [NE*BKW-1:0] wr_sch_bank, rd_sch_bank;
    logic [NE*RW-1:0]  wr_sch_row,  rd_sch_row;

    mc_storage_plane #(
        .AXI_ID_WIDTH  (IW),
        .AXI_DATA_WIDTH(DW),
        .NUM_RANKS     (1),
        .NUM_BANKS     (NB),
        .ROW_WIDTH     (RW),
        .COL_WIDTH     (CW),
        .AXI_BEATS_PER_BURST(BEATS),
        .NUM_ENTRIES   (NE),
        .RD_RET_DEPTH  (4),
        .WR_MERGE_EN   (1'b0),
        .RD_MERGE_EN   (RD_MERGE)
    ) u_store (
        .aclk           (clk),
        .aresetn        (rst_n),
        .aw_push_bank_i (aw_bank),
        .aw_push_row_i  (aw_row),
        .ar_push_bank_i (ar_bank),
        .ar_push_row_i  (ar_row),
        .rd_issue_valid_i (rd_iss_v),
        .rd_issue_slot_i  (rd_iss_slot),
        .wr_commit_valid_i(wr_cmt_v),
        .wr_commit_slot_i (wr_cmt_slot),
        .wr_sch_valid_o (wr_sch_valid),
        .wr_sch_pend_o  (wr_sch_pend),
        .wr_sch_bank_o  (wr_sch_bank),
        .wr_sch_row_o   (wr_sch_row),
        .rd_sch_valid_o (rd_sch_valid),
        .rd_sch_bank_o  (rd_sch_bank),
        .rd_sch_row_o   (rd_sch_row)
    );

    always_comb if (rd_iss_v) assume (rd_sch_valid[rd_iss_slot]);
    always_comb if (wr_cmt_v) assume (wr_sch_valid[wr_cmt_slot]);

    // ---- the tracker -------------------------------------------------------
    logic [NE-1:0] rd_hit, rd_hit_next, wr_hit, wr_hit_next;
    mc_row_hit_track #(.NUM_ENTRIES(NE), .NUM_BANKS(NB), .ROW_WIDTH(RW)) u_dut (
        .aclk              (clk),
        .aresetn           (rst_n),
        .bank_row_active_i (act),
        .bank_open_row_i   (open),
        .rd_load_i         (rd_sch_valid),
        .rd_bank_i         (rd_sch_bank),
        .rd_row_i          (rd_sch_row),
        .rd_push_bank_i    (ar_bank),
        .rd_push_row_i     (ar_row),
        .rd_hit_o          (rd_hit),
        .rd_hit_next_o     (rd_hit_next),
        .wr_load_i         (wr_sch_pend | wr_sch_valid),
        .wr_bank_i         (wr_sch_bank),
        .wr_row_i          (wr_sch_row),
        .wr_push_bank_i    (aw_bank),
        .wr_push_row_i     (aw_row),
        .wr_hit_o          (wr_hit),
        .wr_hit_next_o     (wr_hit_next)
    );

    // ---- the held bit is the compare ----------------------------------------
    for (genvar e = 0; e < NE; e++) begin : g_slot
        wire [BKW-1:0] rb = rd_sch_bank[e*BKW +: BKW];
        wire [BKW-1:0] wb = wr_sch_bank[e*BKW +: BKW];
        wire [RW-1:0]  rr = rd_sch_row[e*RW +: RW];
        wire [RW-1:0]  wr = wr_sch_row[e*RW +: RW];
        always_comb begin
            if (rst_n) begin
                assert (rd_hit[e]      == (q_act[rb] && (rr == q_open[rb])));
                assert (wr_hit[e]      == (q_act[wb] && (wr == q_open[wb])));
                assert (rd_hit_next[e] == (act[rb]   && (rr == open[rb])));
                assert (wr_hit_next[e] == (act[wb]   && (wr == open[wb])));
            end
        end
    end

    // ---- the store contract the tracker relies on (mc_row_hit_track's
    // header; formal_row_hit_track_contract.sv proves it sufficient) --------
    logic [NE-1:0]     q_rd_vis, q_wr_vis;
    logic [NE*BKW-1:0] q_rd_bank, q_wr_bank;
    logic [NE*RW-1:0]  q_rd_row,  q_wr_row;
    logic [BKW-1:0]    q_ar_bank, q_aw_bank;
    logic [RW-1:0]     q_ar_row,  q_aw_row;
    always_ff @(posedge clk) begin
        q_rd_vis  <= rst_n ? rd_sch_valid : '0;
        q_wr_vis  <= rst_n ? (wr_sch_pend | wr_sch_valid) : '0;
        q_rd_bank <= rd_sch_bank; q_wr_bank <= wr_sch_bank;
        q_rd_row  <= rd_sch_row;  q_wr_row  <= wr_sch_row;
        q_ar_bank <= ar_bank; q_aw_bank <= aw_bank;
        q_ar_row  <= ar_row;  q_aw_row  <= aw_row;
    end
    for (genvar e = 0; e < NE; e++) begin : g_contract
        wire rd_rise = rd_sch_valid[e] && !q_rd_vis[e];
        wire wr_rise = (wr_sch_pend[e] || wr_sch_valid[e]) && !q_wr_vis[e];
        wire rd_chg  = (rd_sch_bank[e*BKW +: BKW] != q_rd_bank[e*BKW +: BKW])
                    || (rd_sch_row [e*RW  +: RW ] != q_rd_row [e*RW  +: RW ]);
        wire wr_chg  = (wr_sch_bank[e*BKW +: BKW] != q_wr_bank[e*BKW +: BKW])
                    || (wr_sch_row [e*RW  +: RW ] != q_wr_row [e*RW  +: RW ]);
        always_comb begin
            if (rst_n && r_past_valid && r_past2) begin
                if (rd_chg)  assert (rd_rise);
                if (wr_chg)  assert (wr_rise);
                if (rd_rise) assert (rd_sch_bank[e*BKW +: BKW] == q_ar_bank
                                     && rd_sch_row[e*RW +: RW] == q_ar_row);
                if (wr_rise) assert (wr_sch_bank[e*BKW +: BKW] == q_aw_bank
                                     && wr_sch_row[e*RW +: RW] == q_aw_row);
            end
        end
    end

    // ---- not vacuous: a held hit on both sides, a slot loaded on a hit,
    // and a bit cleared by a close while its slot stays live -----------------
    always_comb begin
        if (rst_n) begin
            c_rd_hit:   cover (|(rd_hit & rd_sch_valid));
            c_wr_hit:   cover (|(wr_hit & wr_sch_valid));
            c_two_open: cover ($countones(w_ev) == 2 && |rd_sch_valid);
        end
    end
endmodule

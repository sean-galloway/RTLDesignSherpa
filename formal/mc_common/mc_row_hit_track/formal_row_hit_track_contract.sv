// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// Formal harness: mc_row_hit_track against the STORE CONTRACT, unbounded
// (memory-controllers MC-033 cut 1).
//
// The store is abstract: free per-slot bank / row / visible bits constrained
// only by the contract the tracker documents --
//   C1  a slot's bank / row change only in the cycle it becomes visible
//       (load rises), and
//   C2  in that cycle they are the push of the cycle before.
// formal_row_hit_track.sv checks C1 / C2 on the real mc_storage_plane
// (bounded); this file proves that C1 / C2 make the held bit exact, by
// k-induction, for every slot, valid or not:
//   hit_o[e]      == q_act[bank_e] && row_e == q_open[bank_e]   (registered image)
//   hit_next_o[e] == act[bank_e]   && row_e == open[bank_e]     (live image)
// with mc_bank_timers' one structural fact assumed: at most two banks open
// a row in one cycle.

`timescale 1ns / 1ps

module formal_row_hit_track_contract #(
    parameter int NE  = 4,
    parameter int NB  = 8,
    parameter int RW  = 4,
    parameter int BKW = $clog2(NB)
) (
    input logic clk
);
    logic rst_n;
    initial assume (!rst_n);
    logic r_past_valid = 1'b0;
    always_ff @(posedge clk) r_past_valid <= 1'b1;
    always_comb if (r_past_valid) assume (rst_n);

    (* anyseq *) logic [NB-1:0]         act;
    (* anyseq *) logic [NB-1:0][RW-1:0] open;
    (* anyseq *) logic [NE-1:0]         rd_vis,  wr_vis;
    (* anyseq *) logic [NE*BKW-1:0]     rd_bank, wr_bank;
    (* anyseq *) logic [NE*RW-1:0]      rd_row,  wr_row;
    (* anyseq *) logic [BKW-1:0]        rd_pbank, wr_pbank;
    (* anyseq *) logic [RW-1:0]         rd_prow,  wr_prow;

    // the registered image (the arbiter's r_bank_*), and last cycle's store
    logic [NB-1:0]         q_act;
    logic [NB-1:0][RW-1:0] q_open;
    logic [NE-1:0]         q_rd_vis, q_wr_vis;
    logic [NE*BKW-1:0]     q_rd_bank, q_wr_bank;
    logic [NE*RW-1:0]      q_rd_row,  q_wr_row;
    logic [BKW-1:0]        q_rd_pbank, q_wr_pbank;
    logic [RW-1:0]         q_rd_prow,  q_wr_prow;
    always_ff @(posedge clk or negedge rst_n)
        if (!rst_n) begin
            q_act <= '0; q_open <= '0;
            q_rd_vis <= '0; q_wr_vis <= '0;
        end else begin
            q_act <= act; q_open <= open;
            q_rd_vis <= rd_vis; q_wr_vis <= wr_vis;
        end
    // reset-free, as the CAMs' tag arrays
    always_ff @(posedge clk) begin
        q_rd_bank <= rd_bank; q_wr_bank <= wr_bank;
        q_rd_row  <= rd_row;  q_wr_row  <= wr_row;
        q_rd_pbank <= rd_pbank; q_wr_pbank <= wr_pbank;
        q_rd_prow  <= rd_prow;  q_wr_prow  <= wr_prow;
    end

    // a store holds nothing out of reset
    always_comb if (!rst_n) assume (rd_vis == '0 && wr_vis == '0);

    logic [NB-1:0] w_ev;
    always_comb
        for (int b = 0; b < NB; b++)
            w_ev[b] = act[b] && (!q_act[b] || (open[b] != q_open[b]));
    always_comb if (rst_n) assume ($countones(w_ev) <= 2);

    // C1 / C2, per slot
    for (genvar e = 0; e < NE; e++) begin : g_contract
        wire rd_rise = rd_vis[e] && !q_rd_vis[e];
        wire wr_rise = wr_vis[e] && !q_wr_vis[e];
        wire rd_chg  = (rd_bank[e*BKW +: BKW] != q_rd_bank[e*BKW +: BKW])
                    || (rd_row [e*RW  +: RW ] != q_rd_row [e*RW  +: RW ]);
        wire wr_chg  = (wr_bank[e*BKW +: BKW] != q_wr_bank[e*BKW +: BKW])
                    || (wr_row [e*RW  +: RW ] != q_wr_row [e*RW  +: RW ]);
        always_comb begin
            if (r_past_valid) begin
                if (rd_chg) assume (rd_rise);
                if (wr_chg) assume (wr_rise);
                if (rd_rise) assume (rd_bank[e*BKW +: BKW] == q_rd_pbank
                                     && rd_row[e*RW +: RW] == q_rd_prow);
                if (wr_rise) assume (wr_bank[e*BKW +: BKW] == q_wr_pbank
                                     && wr_row[e*RW +: RW] == q_wr_prow);
            end
        end
    end

    logic [NE-1:0] rd_hit, rd_hit_next, wr_hit, wr_hit_next;
    mc_row_hit_track #(.NUM_ENTRIES(NE), .NUM_BANKS(NB), .ROW_WIDTH(RW)) u_dut (
        .aclk              (clk),
        .aresetn           (rst_n),
        .bank_row_active_i (act),
        .bank_open_row_i   (open),
        .rd_load_i         (rd_vis),
        .rd_bank_i         (rd_bank),
        .rd_row_i          (rd_row),
        .rd_push_bank_i    (rd_pbank),
        .rd_push_row_i     (rd_prow),
        .rd_hit_o          (rd_hit),
        .rd_hit_next_o     (rd_hit_next),
        .wr_load_i         (wr_vis),
        .wr_bank_i         (wr_bank),
        .wr_row_i          (wr_row),
        .wr_push_bank_i    (wr_pbank),
        .wr_push_row_i     (wr_prow),
        .wr_hit_o          (wr_hit),
        .wr_hit_next_o     (wr_hit_next)
    );

    for (genvar e = 0; e < NE; e++) begin : g_slot
        wire [BKW-1:0] rb = rd_bank[e*BKW +: BKW];
        wire [BKW-1:0] wb = wr_bank[e*BKW +: BKW];
        wire [RW-1:0]  rr = rd_row[e*RW +: RW];
        wire [RW-1:0]  wr = wr_row[e*RW +: RW];
        always_comb begin
            if (rst_n) begin
                assert (rd_hit[e]      == (q_act[rb] && (rr == q_open[rb])));
                assert (wr_hit[e]      == (q_act[wb] && (wr == q_open[wb])));
                assert (rd_hit_next[e] == (act[rb]   && (rr == open[rb])));
                assert (wr_hit_next[e] == (act[wb]   && (wr == open[wb])));
            end
        end
    end

    always_comb begin
        if (rst_n) begin
            cover (|(rd_hit & rd_vis) && $countones(w_ev) == 2);
            cover (|(wr_hit & wr_vis & ~(wr_vis & ~q_wr_vis)));
        end
    end
endmodule

// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_agg_cam
// Purpose: The aggregation CAM's slot core (memory-controllers MC-044,
//          common-ip/docs/mc_agg_cam.md). NUM_ENTRIES slots, each one DRAM
//          burst of ONE AXI id, gathering consecutive same-id sub-burst
//          transactions (members) until the entry leaves. Direction-agnostic:
//          mc_agg_wr and mc_agg_rd wrap it with their AXI handling and
//          payload (write data, read member boundaries).
//
//          The insert / age structure is the record CAMs' (mc_rec_rd_cam,
//          mc_rec_wr_cam), ruled Q7: a registered lowest free slot, an age
//          matrix r_older[i][j] (i allocated before j) set at allocate, and
//          eviction decided from flops only.
//
//          A query (q_*) describes the transaction at the host port this
//          cycle. The core answers, combinationally from flops:
//            q_hit_o   a live entry it may join: same id, same burst, open,
//                      member room, and for reads (RD = 1) the member starts
//                      exactly at the entry's next beat (contiguous, ascending)
//            q_sid_o   a live, unemitted entry of the same id that it may NOT
//                      join. The entry is closed (it takes no more members).
//                      The transaction may still ALLOCATE a new entry -- the
//                      older same-id entries leave first, below -- but it may
//                      not pass through the CAM until they have all left
//            q_free_o  a free slot (q_free_slot_o)
//          The wrapper fires do_merge_i / do_alloc_i with the handshake.
//
//          Life of an entry (exact, from flops; ruled Q4):
//            allocate : age = cfg_age_i, nmem = 1
//            join     : nmem += 1 (consecutive same-id members only, Q1)
//            eligible : open && elig_i && (closed || age == 0 || full_i ||
//                       nmem == max || !enable || !backlog || idle)
//                       [Q4 exits, Q5; idle evict, ruled 2026-12-14]
//                       && no OLDER open entry of the same id (same-id
//                       entries leave in allocation order, the AXI order)
//            leave    : ev_take_i / ev_take_slot_i (the downstream took the
//                       merged command; the wrapper holds an offered entry
//                       until it is taken, so the AXI payload stays stable):
//                       the entry stops being open; its slot stays busy until
//                       slot_free_i (the write side drains its W first)
//          The oldest eligible entry is offered (ev_valid_o / ev_slot_o).
//
// Parameters:
//   - NUM_ENTRIES: slots (PRD range 2..8, starting point 4; ruled Q8)
//   - IW: AXI id width; BAW: burst-address width (address >> burst bytes)
//   - BEATS: AXI beats per DRAM burst; BW: a beat index's width
//   - AGEW: age counter width (6: AGG.age 0..63); MW: member count width
//   - RD: 1 = read rule (a member starts at the entry's next beat)
// Notes:
//   - q_* must be stable while q_valid_i waits (AXI: a valid AW / AR holds).
//   - The core never reorders same-id transactions: only the youngest open
//     entry of an id is joinable (a same-id transaction that cannot join
//     closes it), same-id entries leave oldest first, and a pass-through
//     waits until no entry of its id is open (q_sid_o).
//
// Documentation: common-ip/docs/mc_agg_cam.md
`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_agg_cam #(
    parameter int NUM_ENTRIES = 4,
    parameter int IW          = 8,
    parameter int BAW         = 28,
    parameter int BEATS       = 2,
    parameter int AGEW        = 6,
    parameter int MW          = 3,
    parameter bit RD          = 1'b0,
    parameter int BW          = (BEATS > 1) ? $clog2(BEATS) : 1,
    parameter int PTRW        = (NUM_ENTRIES > 1) ? $clog2(NUM_ENTRIES) : 1
) (
    input  logic                    aclk,
    input  logic                    aresetn,

    input  logic                    cfg_enable_i,
    input  logic [AGEW-1:0]         cfg_age_i,
    input  logic                    backlog_i,      // older work of this direction is queued
    input  logic                    idle_i,         // the host port has been idle AGG.idle cycles

    // ---- query: the host transaction this cycle ----------------------------
    input  logic                    q_valid_i,
    input  logic [IW-1:0]           q_id_i,
    input  logic [BAW-1:0]          q_ba_i,         // burst address
    input  logic [BW-1:0]           q_sb_i,         // first beat in the burst
    input  logic [BW-1:0]           q_eb_i,         // last beat in the burst
    input  logic                    q_agg_i,        // aggregable (sub-burst, inside one burst)
    output logic                    q_hit_o,
    output logic [PTRW-1:0]         q_hit_slot_o,
    output logic                    q_sid_o,
    output logic                    q_free_o,
    output logic [PTRW-1:0]         q_free_slot_o,
    input  logic                    do_merge_i,     // join q_hit_slot_o (handshake)
    input  logic                    do_alloc_i,     // allocate q_free_slot_o (handshake)
    input  logic                    alloc_closed_i, // ... closed: parked only to keep same-id order

    // ---- eviction -----------------------------------------------------------
    input  logic [NUM_ENTRIES-1:0]  elig_i,         // payload ready (write: every member's W in)
    input  logic [NUM_ENTRIES-1:0]  full_i,         // the burst is complete
    output logic                    ev_valid_o,
    output logic [PTRW-1:0]         ev_slot_o,
    output logic                    ev_expired_o,   // the offered entry's age has run out
    input  logic                    ev_take_i,      // the downstream took the offered entry
    input  logic [PTRW-1:0]         ev_take_slot_i, // ... this one (the wrapper holds an offer)
    input  logic                    slot_free_i,    // free slot_free_slot_i (after its drain)
    input  logic [PTRW-1:0]         slot_free_slot_i,

    // ---- per-slot state for the wrapper (flops) -----------------------------
    output logic [NUM_ENTRIES-1:0]  open_o,
    output logic [NUM_ENTRIES*MW-1:0] nmem_o,
    output logic [NUM_ENTRIES*IW-1:0] id_o,
    output logic [NUM_ENTRIES*BAW-1:0] ba_o,
    output logic [NUM_ENTRIES*(BW+1)-1:0] nb_o      // read: next beat (last member's eb + 1, BEATS = full)
);

    localparam logic [MW-1:0] NMEM_MAX = '1;

    logic [NUM_ENTRIES-1:0]  r_busy;     // allocated, not yet freed
    logic [NUM_ENTRIES-1:0]  r_open;     // allocated, not yet emitted
    logic [NUM_ENTRIES-1:0]  r_cl;       // closed: leaves at once
    logic [IW-1:0]           r_id   [NUM_ENTRIES];
    logic [BAW-1:0]          r_ba   [NUM_ENTRIES];
    logic [AGEW-1:0]         r_age  [NUM_ENTRIES];
    logic [MW-1:0]           r_nmem [NUM_ENTRIES];
    logic [BW:0]             r_nb   [NUM_ENTRIES];   // one bit wider: BEATS fits
    logic [NUM_ENTRIES-1:0]  r_older [NUM_ENTRIES];  // [i][j]: i allocated before j
    logic                    r_have_free;
    logic [PTRW-1:0]         r_free;

    // ---- query ------------------------------------------------------------------
    logic [NUM_ENTRIES-1:0] w_same, w_hit, w_sid;
    always_comb begin
        for (int k = 0; k < NUM_ENTRIES; k++) begin
            w_same[k] = r_open[k] && (r_id[k] == q_id_i);
            w_hit[k]  = w_same[k] && q_agg_i && !r_cl[k] && (r_ba[k] == q_ba_i)
                     && (r_nmem[k] != NMEM_MAX)
                     && (!RD || (r_nb[k] == {1'b0, q_sb_i}));
            w_sid[k]  = w_same[k] && !w_hit[k];
        end
    end
    // at most one open, unclosed entry per id exists (a new same-id entry is
    // allocated only after q_sid_o closed the others), so w_hit is one-hot
    // or zero
    always_comb begin
        q_hit_slot_o = '0;
        for (int k = NUM_ENTRIES - 1; k >= 0; k--)
            if (w_hit[k]) q_hit_slot_o = PTRW'(k);
    end
    assign q_hit_o       = q_valid_i && |w_hit;
    assign q_sid_o       = q_valid_i && |w_sid;
    assign q_free_o      = r_have_free;
    assign q_free_slot_o = r_free;

    // ---- eviction: the oldest eligible entry -------------------------------------
    // w_older_same[k]: an older open entry has k's id (k must wait for it)
    logic [NUM_ENTRIES-1:0] w_older_same;
    always_comb
        for (int k = 0; k < NUM_ENTRIES; k++) begin
            w_older_same[k] = 1'b0;
            for (int j = 0; j < NUM_ENTRIES; j++)
                if (j != k && r_open[j] && r_older[j][k] && (r_id[j] == r_id[k]))
                    w_older_same[k] = 1'b1;
        end
    logic [NUM_ENTRIES-1:0] w_elig, w_pick;
    always_comb begin
        for (int k = 0; k < NUM_ENTRIES; k++)
            w_elig[k] = r_open[k] && elig_i[k] && !w_older_same[k]
                     && (r_cl[k] || (r_age[k] == '0) || full_i[k] || (r_nmem[k] == NMEM_MAX)
                         || !cfg_enable_i || !backlog_i || idle_i);
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            w_pick[i] = w_elig[i];
            for (int j = 0; j < NUM_ENTRIES; j++)
                if (j != i && w_elig[j] && r_older[j][i]) w_pick[i] = 1'b0;
        end
    end
    always_comb begin
        ev_slot_o = '0;
        for (int k = NUM_ENTRIES - 1; k >= 0; k--)
            if (w_pick[k]) ev_slot_o = PTRW'(k);
    end
    assign ev_valid_o   = |w_pick;
    assign ev_expired_o = (r_age[ev_slot_o] == '0);

    // ---- next busy / free slot (registered lowest free, the record CAMs') -------
    logic [NUM_ENTRIES-1:0] w_busy_nx;
    logic                   w_nf_have;
    logic [PTRW-1:0]        w_nf_slot;
    always_comb begin
        w_busy_nx = r_busy;
        if (slot_free_i)              w_busy_nx[slot_free_slot_i] = 1'b0;
        if (do_alloc_i && r_have_free) w_busy_nx[r_free]          = 1'b1;
        w_nf_have = !(&w_busy_nx);
        w_nf_slot = '0;
        for (int k = NUM_ENTRIES - 1; k >= 0; k--)
            if (!w_busy_nx[k]) w_nf_slot = PTRW'(k);
    end

    // ---- payload (reset-free: read only through r_open / r_busy) ------------------
    always_ff @(posedge aclk) begin
        for (int k = 0; k < NUM_ENTRIES; k++)
            if (r_open[k] && (r_age[k] != '0)) r_age[k] <= r_age[k] - 1'b1;
        if (do_merge_i && q_hit_o) begin
            r_nmem[q_hit_slot_o] <= r_nmem[q_hit_slot_o] + 1'b1;
            r_nb  [q_hit_slot_o] <= {1'b0, q_eb_i} + 1'b1;
        end
        if (do_alloc_i && r_have_free) begin
            r_id  [r_free] <= q_id_i;
            r_ba  [r_free] <= q_ba_i;
            r_age [r_free] <= cfg_age_i;
            r_nmem[r_free] <= MW'(1);
            r_nb  [r_free] <= {1'b0, q_eb_i} + 1'b1;
        end
    end

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_busy      <= '0;
            r_open      <= '0;
            r_cl        <= '0;
            r_have_free <= 1'b1;
            r_free      <= '0;
            for (int i = 0; i < NUM_ENTRIES; i++) r_older[i] <= '0;
        end else begin
            r_busy      <= w_busy_nx;
            r_have_free <= w_nf_have;
            r_free      <= w_nf_slot;
            // a same-id transaction that cannot join closes the open entry
            if (q_sid_o) r_cl <= r_cl | w_sid;
            if (ev_take_i) r_open[ev_take_slot_i] <= 1'b0;
            if (do_alloc_i && r_have_free) begin
                r_open[r_free] <= 1'b1;
                r_cl  [r_free] <= alloc_closed_i;
                for (int j = 0; j < NUM_ENTRIES; j++) begin
                    r_older[r_free][j] <= 1'b0;
                    if (j != int'(r_free)) r_older[j][r_free] <= 1'b1;
                end
            end
        end
    )

    always_comb begin
        for (int k = 0; k < NUM_ENTRIES; k++) begin
            nmem_o[k*MW +: MW]   = r_nmem[k];
            id_o  [k*IW +: IW]   = r_id[k];
            ba_o  [k*BAW +: BAW] = r_ba[k];
            nb_o  [k*(BW+1) +: BW+1] = r_nb[k];
        end
    end
    assign open_o = r_open;


endmodule : mc_agg_cam

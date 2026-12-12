// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Package: mc_rec_pkg
// Purpose: Types of the record store (memory-controllers MC-043,
//          common-ip/docs/mc_record_store.md). A record is one CAM entry
//          holding the part of one AR (or AW) that falls in one page chunk.
//
//          Padded like mc_common_pkg's decoded_addr_t so the types can live
//          in a package: a block uses the low bits its own parameters name
//          (BKW, ROW_WIDTH, COL_WIDTH, AXI_ID_WIDTH, the beat-index width)
//          and the rest of each field is zero.
//
//          This package is separate from mc_common_pkg on purpose: every
//          existing block (mc_rd_cmd_cam, mc_wr_data_cam, granite, gabbro,
//          scoria) compiles mc_common_pkg, and a record type added there
//          would change nothing they build but would put every one of them
//          in the record store's compile closure.
`timescale 1ns / 1ps

package mc_rec_pkg;

    import mc_common_pkg::*;

    parameter int MC_REC_BANK_W = MC_HEAD_BANK_W;  // 4: NUM_BANKS <= 16
    parameter int MC_REC_ROW_W  = MC_HEAD_ROW_W;   // 18
    parameter int MC_REC_COL_W  = 14;              // as decoded_addr_t.col
    parameter int MC_REC_ID_W   = 16;              // AXI id, AXI_ID_WIDTH <= 16
    // Bursts in a record, 1..256. 256 bursts (a 256-beat AXI burst at one AXI
    // beat per DRAM burst, the pumice board geometry, inside one page) needs
    // NINE bits: the spec's "8 (up to 256)" cannot hold 256.
    parameter int MC_REC_LEFT_W = 9;
    // A beat index inside one DRAM burst: AXI_BEATS_PER_BURST <= 16.
    parameter int MC_REC_BEAT_W = 4;

    //=========================================================================
    // The read record, as the record intake presents it at insert
    //=========================================================================
    // One per page chunk of an AR, in AR order (the records of one AR are
    // pushed back to back, address order). Field meaning:
    //   bank, row : the chunk's (bank, row); constant for the record's life.
    //   col       : the column of the record's FIRST burst, burst-aligned
    //               (the CAM steps it by the burst's column stride per issue).
    //   id, qos   : the AR's AXI id and AxQOS.
    //   left      : DRAM bursts the record covers, 1..256 (0 is illegal).
    //   skip      : AXI beats of the FIRST burst that lie before the request
    //               (0..AXI_BEATS_PER_BURST-1): dropped on R.
    //   keep      : INDEX of the last AXI beat of the LAST burst that lies
    //               inside the request (0..AXI_BEATS_PER_BURST-1); later beats
    //               are dropped on R. (The spec calls it "the beats of its last
    //               burst inside the request"; that count is keep + 1, stored
    //               as an index so it fits log2(beats) bits.)
    //               One-burst record: beats skip..keep, skip <= keep.
    //   rlast     : the record holds the AR's last beat (RLAST rides its last
    //               burst's beat `keep`).
    typedef struct packed {
        logic [MC_REC_BANK_W-1:0] bank;
        logic [MC_REC_ROW_W-1:0]  row;
        logic [MC_REC_COL_W-1:0]  col;
        logic [MC_REC_ID_W-1:0]   id;
        logic [3:0]               qos;
        logic [MC_REC_LEFT_W-1:0] left;
        logic [MC_REC_BEAT_W-1:0] skip;
        logic [MC_REC_BEAT_W-1:0] keep;
        logic                     rlast;
    } mc_rec_rd_t;

    //=========================================================================
    // Record-store events: mc_store_ev_t plus STEP
    //=========================================================================
    // base : the pooled CAM's events as before (mc_common_pkg mc_store_ev_t):
    //        ins/alloc at a record's insert; pop/free at its LAST burst's issue.
    // step : a burst issued from step_slot and the record stays (it has more
    //        bursts): no pop, head / head2 do not move; the record's col and
    //        left (and so behind_same_row's own left > 1 term) change.
    // A burst issue is exactly one of step and base.pop.
    typedef struct packed {
        mc_store_ev_t               base;
        logic                       step;
        logic [MC_HEAD_SLOT_W-1:0]  step_slot;
        logic [MC_HEAD_BANK_W-1:0]  step_bank;
    } mc_rec_ev_t;

    //=========================================================================
    // The write record, as the record intake presents it at insert
    //=========================================================================
    // One per page chunk of an AW, in AW order; the records of one AW are
    // pushed back to back in address order, and every record of an earlier
    // AW before any of a later one (mc_rec_wr_cam's W stream positions and
    // its B release queue both rely on that order). Fields as mc_rec_rd_t:
    //   bank, row, col, id, qos, left : as the read record.
    //   skip  : AXI beats of the FIRST burst before the request
    //           (0..AXI_BEATS_PER_BURST-1); the W fill writes them with
    //           strobe 0. Non-zero only on an AW's first record.
    //   keep  : INDEX of the last requested AXI beat of the LAST burst
    //           (0..AXI_BEATS_PER_BURST-1); the beats after it are written
    //           with strobe 0. Below the top index only on an AW's last
    //           record. One-burst record: beats skip..keep, skip <= keep.
    //   first : the AW's first record: it takes the AW's B release-queue
    //           entry (and the AW's id for the B).
    //   last  : the AW's last record: the entry's record count k is final.
    // NOT carried: the record's W stream position (widx). The CAM keeps the
    // running burst count of everything admitted and assigns it at insert,
    // which is the spec's "adder at the intake" moved next to the stream it
    // indexes (mc_rec_wr_cam header).
    // The W beats themselves are the host's, unpadded, in AW order: the CAM
    // consumes exactly sum(beats inside each record's window) of them.
    //
    // mc_rec_ev_t on the WRITE side (mc_rec_wr_cam) differs from the read
    // side in one way: base.rsync IS raised. A write record can run out of
    // filled W data mid-record. Its burst issues as `step`, but it then
    // leaves the schedulable set for pending, and that step carries rsync on
    // its bank. It is not reported as a pop: the exact records would then
    // drop it from the older records' behind_same_row although it is still
    // pending on that row. When its data lands it comes back through base.ins
    // if it is the youngest schedulable record of its bank, otherwise rsync.
    // The read side never goes pending (no data to wait for), so it never
    // needs rsync.
    typedef struct packed {
        logic [MC_REC_BANK_W-1:0] bank;
        logic [MC_REC_ROW_W-1:0]  row;
        logic [MC_REC_COL_W-1:0]  col;
        logic [MC_REC_ID_W-1:0]   id;
        logic [3:0]               qos;
        logic [MC_REC_LEFT_W-1:0] left;
        logic [MC_REC_BEAT_W-1:0] skip;
        logic [MC_REC_BEAT_W-1:0] keep;
        logic                     first;
        logic                     last;
    } mc_rec_wr_t;

endpackage : mc_rec_pkg

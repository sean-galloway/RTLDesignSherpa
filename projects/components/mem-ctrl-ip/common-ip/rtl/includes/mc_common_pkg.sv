// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_common_pkg
// Purpose: Family-shared types for the memory-controller research IPs
//          (pumice DDR2/LPDDR2, scoria DDR3/LPDDR3, andesite DDR4/LPDDR4)
//
// Documentation:
//   projects/components/mem-ctrl-ip/common-ip/docs/01_mem_ctrl_pkg.md
//     (family doc 01 — owns the memtype encoding design, Table 1.0)
//   projects/components/mem-ctrl-ip/common-ip/docs/mc_common_pkg_knobs.md
//     (Phase 2 knob inventory: what moved, what stayed, legacy-CSR ruling)
//
// Extracted 2026-10-10 in the mem-ctrl-ip research/common/product reorg
// (docs/superpowers/specs/2026-10-09-mem-ctrl-ip-reorg-design.md, Phase 2).
// The three rock packages carried near-identical definitions; this package
// is the single source. Enum encodings are the FAMILY encodings: memtype_e
// per doc 01 (LP axis bit + two-bit generation field), dram_op_e widened to
// 5 bits so OP_MPC exists once (values 5'h00..5'h0F are identical to the
// legacy 4-bit tables in all three rocks — verified table-by-table).
//
// Legacy CSR note: the rocks' PHY_TIMING.memtype CSR field keeps its
// per-rock 1-bit values for Phase 2 (see knobs doc, "legacy CSR values").
// Each rock maps to the family enum at its single hwif cast site.

`timescale 1ns / 1ps

package mc_common_pkg;

    //=========================================================================
    // Memtype Enum (build-time selection, family doc 01 Table 1.0)
    //=========================================================================
    // Bit [2] is the LP axis; bits [1:0] are the generation field
    // (2'b00=gen2, 2'b01=gen3, 2'b10=gen4; 2'b11 is generation 5, reserved
    // for basalt). 3'b011 / 3'b111 stay illegal -- decode them as an error,
    // never alias.

    typedef enum logic [2:0] {
        MEMTYPE_DDR2   = 3'b000,
        MEMTYPE_DDR3   = 3'b001,
        MEMTYPE_DDR4   = 3'b010,
        MEMTYPE_LPDDR2 = 3'b100,
        MEMTYPE_LPDDR3 = 3'b101,
        MEMTYPE_LPDDR4 = 3'b110
    } memtype_e;

    //=========================================================================
    // DRAM Command Opcodes (family encoding)
    //=========================================================================
    // 5-bit encoding shared between the scheduler/arbiter, the DFI command
    // formatter, the init sequencer, refresh, ZQ, training and the CAMs.
    // The wire-level translation per memtype lives in each rock's DFI
    // command formatter. Values 5'h00..5'h0F match every rock's legacy
    // 4-bit table exactly; OP_MPC is the LPDDR4 addition.

    typedef enum logic [4:0] {
        OP_NOP    = 5'h00,
        OP_ACT    = 5'h01,
        OP_RD     = 5'h02,
        OP_RDA    = 5'h03,   // RD with auto-precharge
        OP_WR     = 5'h04,
        OP_WRA    = 5'h05,   // WR with auto-precharge
        OP_PRE    = 5'h06,
        OP_PREA   = 5'h07,   // PRE all banks
        OP_REF    = 5'h08,   // REFab (all-bank refresh)
        OP_REFPB  = 5'h09,   // REFpb (per-bank); controller-named for LP parts
        OP_MRS    = 5'h0A,   // MR0..MRn per generation
        OP_ZQCS   = 5'h0B,   // ZQ calibration short (periodic maintenance)
        OP_ZQCL   = 5'h0C,   // ZQ calibration long (init, and tZQoper)
        OP_SREFE  = 5'h0D,   // Self-refresh entry
        OP_SREFX  = 5'h0E,   // Self-refresh exit
        OP_DPDE   = 5'h0F,   // Deep-power-down entry (LPDDR family)
        OP_MPC    = 5'h10    // LPDDR4 multipurpose command; CA-bus encoding
                             // per the andesite kmap book
    } dram_op_e;

    //=========================================================================
    // Bank-Machine State
    //=========================================================================

    typedef enum logic [2:0] {
        BANK_IDLE        = 3'h0,
        BANK_ACTIVATING  = 3'h1,
        BANK_ACTIVE      = 3'h2,
        BANK_RD_BUSY     = 3'h3,
        BANK_WR_BUSY     = 3'h4,
        BANK_PRECHARGING = 3'h5,
        BANK_REFRESHING  = 3'h6
    } bank_state_e;

    //=========================================================================
    // Page Policy
    //=========================================================================
    // 2'h2 was PAGE_POLICY_HAPPY_HYBRID in pumice -- retired 2026-08-25 (the
    // HAPPY predictor was never wired into the rearchitected core; its
    // successors live in the rock page-policy FUBs behind policy_mode).

    typedef enum logic [1:0] {
        PAGE_POLICY_OPEN  = 2'h0,
        PAGE_POLICY_CLOSE = 2'h1,
        PAGE_POLICY_RSVD  = 2'h3
    } page_policy_e;

    //=========================================================================
    // Per-(rank,bank) Decoded Address Tuple
    //=========================================================================
    // Output of each rock's addr_mapper, consumed by the CAMs. Padded, not
    // sized to the part (18-bit rows cover the DDR3 design point with
    // headroom; 14-bit cols likewise).

    typedef struct packed {
        logic [3:0]  rank;    // pad to 4 bits; actual width is $clog2(NUM_RANKS)
        logic [3:0]  bank;    // pad to 4 bits; DDR3 is 8 banks -> 3 used
        logic [17:0] row;     // pad to 18 bits; MT41J256M16 uses 15
        logic [13:0] col;     // pad to 14 bits; MT41J256M16 uses 10
    } decoded_addr_t;

    //=========================================================================
    // Storage -> scheduler per-bank head record (the plane contract)
    //=========================================================================
    // One record per (direction, bank), REGISTERED at the storage-plane edge:
    // the oldest schedulable entry of that bank (and, as a second record, the
    // one behind it). Every storage backend presents the same record
    // (mc_bank_head_records derives it from the record CAMs' (mc_store_cam)
    // per-entry vectors + age matrix; a per-bank FIFO backend reads it off its
    // head register), so the scheduler plane never sees a backend's internal
    // arrays. Padded like decoded_addr_t so the type can live in the package.
    // What is NOT here, on purpose: bank (the record's index IS the bank),
    // id/last (B consolidation stays in the backend), and any hit/miss flag
    // (hit classification is sched-local against the open row it owns --
    // MC-003 evidence section 17, the plane-boundary rule).
    // mc_scheduler_plane SCHED_CORE values
    parameter int MC_SCHED_FRFCFS    = 0;   // mc_cmd_arb_frfcfs, the research core (per-entry vectors)
    parameter int MC_SCHED_BANK_PICK = 1;   // mc_cmd_arb_bank, the family core (per-bank head records)

    parameter int MC_HEAD_ROW_W  = 18;
    parameter int MC_HEAD_SLOT_W = 8;   // NUM_ENTRIES <= 256

    typedef struct packed {
        logic                      vld;          // a schedulable entry exists
        // No row / col (removed pumice TASK-063): the pick core has looked
        // the command payload up by slot from the backend's slot fields since
        // 2026-10-24 (pumice TASK-051), so the record's copies were read by
        // nothing in any build (mc_bank_fifo_store had left them 0).
        logic [MC_HEAD_SLOT_W-1:0] slot;         // commit / issue handle
        logic                      behind_empty; // no younger SCHEDULABLE entry of this bank behind this one
        // A younger entry of this bank with the SAME ROW exists behind this
        // one -- schedulable or still pending (a write whose data has not
        // landed). The exact close-on-drain term: a last-of-row column may
        // carry auto-precharge only when this is 0. Counting pending entries
        // is what keeps a half-filled same-row write burst from being chopped
        // by an early AP (pumice BUG-027's mechanism).
        logic                      behind_same_row;
        logic                      age_exceed;   // backend aging policy flag (sched_age_thresh)
        // Row hit against the scheduler's REGISTERED row image (bank_row_active
        // / bank_open_row from the bank timers) as of the cycle the record was
        // formed: one cycle stale by construction, so a consumer ANDs it with
        // the live safe bits (a stale 1 after a PRE is blocked by row_valid; a
        // stale 0 after an ACT costs nothing while tRCD >= 2). Computed here,
        // where the NEXT record value is visible, so that a 14-bit compare and
        // its 16-way open-row fan-in stay out of the scheduler's fire cone
        // (Phase 3 measurement: that cone was the 75 MHz miss).
        logic                      hit;
        // RECORD store only (memory-controllers MC-043). Constant 0 in every
        // other build (pruned). The LSBs, so vld and slot keep their places
        // counted from the MSB. Each is the record's POST-EDGE value, exact
        // like the rest of an exact record (MC-043 timing round 1: the pick
        // core reads them from here, so no slot-indexed CAM lookup sits on
        // its fire cone):
        //   gated : a same-id-gated read (the read CAM's same-id gate closed):
        //           a row candidate, never a column (review finding 2 put it
        //           here as a hint; it is the authority now)
        //   more  : bursts after the record's next one (left > 1)
        //   more2 : ... and after the one behind that (left > 2)
        //   gsoon : a gated read whose gate opens soon (the read CAM's
        //           r_gsoon, mc_common_pkg MC_HX_GSOON): a decode hint only
        logic                      gated;
        logic                      more;
        logic                      more2;
        logic                      gsoon;
    } mc_head_rec_t;

    //=========================================================================
    // Head-record CAM store events (scoria TASK-013)
    //=========================================================================
    // What a CAM (mc_rec_rd_cam / mc_rec_wr_cam, as mc_rec_ev_t's base) does to its entries
    // at the NEXT edge, so mc_bank_head_records HEAD_EXACT can register the
    // records of the post-edge state (no one-cycle lag) and keep a per-bank
    // occupancy count. Every field is the CAM's own handshake or a flop; the
    // CAM drives the struct whether or not anything reads it (unread = pruned).
    //   ins   : a slot becomes SCHEDULABLE (read: the allocating insert; write:
    //           the last data beat of a non-merge fill). It is the youngest
    //           schedulable entry of its bank, or the CAM reports rsync instead.
    //   pop   : a schedulable slot leaves the schedulable set (read issue,
    //           write commit). One per cycle per CAM.
    //   rsync : the candidacy of ins_bank changed in a way the records do not
    //           model (a write merge's first / last beat, a merge-built
    //           write CAM's out-of-age fill); the records show that bank
    //           invalid for one cycle and rebuild.
    //   alloc / free: an entry is allocated / released (the count; alloc_row
    //           also feeds behind_same_row: a write allocates pending).
    parameter int MC_HEAD_BANK_W = 4;   // NUM_BANKS <= 16

    //=========================================================================
    // CAM lookups (pumice TASK-063; the common scheduler path)
    //=========================================================================
    // A CAM-based store (mc_store_cam, the record CAMs) can answer questions the
    // age-ordered head records cannot. Each question is a LOOKUP KIND: a
    // registered per-bank mc_head_rec_t lane formed in mc_bank_head_records
    // from the CAM's per-entry flops, carried mc_store_cam ->
    // mc_scheduler_plane -> mc_cmd_arb_bank as one packed array
    //     mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0]   (lane k = kind k)
    // and built only where the CAM_LOOKUP bit mask (one bit per kind) asks.
    // A new kind = a new index here, its formation in mc_bank_head_records
    // and its consumer in mc_cmd_arb_bank; the ports and every other path of
    // the planes stay as they are. A store that is not a CAM (gabbro's
    // mc_bank_fifo_store) cannot answer and $errors on a non-zero mask.
    //   MC_LU_ROW_HIT : the bank's OLDEST candidate on the bank's open row
    //                   (the registered row image). The pick core takes it
    //                   when the bank's head is no row hit (and not
    //                   age-exceeded): FR-FCFS inside the bank.
    parameter int MC_LU_ROW_HIT = 0;
    parameter int MC_LU_N       = 1;    // kinds defined (the lane count)

    //=========================================================================
    // Record-store extension bits beside a head record (memory-controllers
    // MC-043; mc_bank_head_records RECORD -> mc_cmd_arb_bank REC_LOCK)
    //=========================================================================
    // Per SLOT, from the CAM's flops (rd/wr_slot_x): the scheduler plane's
    // streak cap reads COLOK per entry. The pick core reads the same facts
    // from the head record's gated / more / more2 / gsoon fields (MC-043
    // timing round 1), not by slot. Bit index:
    //   MC_HX_MORE  : the record has bursts after its next one (left > 1)
    //   MC_HX_MORE2 : ... and after the one behind that (left > 2): the pick
    //                 core decides its record lock a cycle ahead on it
    //   MC_HX_COLOK : a COLUMN candidate (the read CAM's same-id gate open);
    //                 a record without it is a row candidate only
    //   MC_HX_GSOON : (MC-043 fix round, round 11 cause 2) a gated read whose
    //                 gate opens soon: its predecessor, the ungated older
    //                 record of its id, had at most 3 bursts left a cycle ago.
    //                 A HINT for the decode only (the pick may request the
    //                 record's column a cycle ahead of the gate, so the
    //                 column can follow the predecessor's last burst at
    //                 tCCD); COLOK stays the authority at the fire
    // Parameters only, no type: nothing reads them unless a record build does.
    parameter int MC_HX_MORE  = 0;
    parameter int MC_HX_MORE2 = 1;
    parameter int MC_HX_COLOK = 2;
    parameter int MC_HX_GSOON = 3;
    //   MC_HX_OLDEST: (MC-043 REF recovery) the oldest live read record of the
    //                 CAM (no live record inserted before it): first-come
    //                 among equals, the pick core's within-class tie-break
    parameter int MC_HX_OLDEST = 4;
    parameter int MC_HX_W     = 5;

    typedef struct packed {
        logic                      ins;
        logic [MC_HEAD_SLOT_W-1:0] ins_slot;
        logic [MC_HEAD_BANK_W-1:0] ins_bank;
        logic [MC_HEAD_ROW_W-1:0]  ins_row;     // the hit / behind_same_row compares
        logic                      pop;
        logic [MC_HEAD_SLOT_W-1:0] pop_slot;
        logic                      rsync;
        logic [MC_HEAD_BANK_W-1:0] rsync_bank;
        logic                      alloc;
        logic [MC_HEAD_SLOT_W-1:0] alloc_slot;
        logic [MC_HEAD_BANK_W-1:0] alloc_bank;
        logic [MC_HEAD_ROW_W-1:0]  alloc_row;
        logic                      free;
        logic [MC_HEAD_BANK_W-1:0] free_bank;
    } mc_store_ev_t;

    //=========================================================================
    // Pick-core policy knobs as runtime values (scoria TASK-012)
    //=========================================================================
    // The behavioural build parameters of both pick cores, carried as one
    // struct so a research build (mc_scheduler_plane RUNTIME_POLICY_KNOBS = 1)
    // can drive them from CSRs. Field = the core parameter of the same name;
    // see mc_cmd_arb_frfcfs / mc_cmd_arb_bank for each mechanism. With
    // RUNTIME_POLICY_KNOBS = 0 (every product build) the struct is not read:
    // the cores use their parameters, bit-identical to before.
    typedef struct packed {
        // shared (both cores)
        logic        close_on_drain;
        // FR-FCFS (mc_cmd_arb_frfcfs)
        logic        prepick_ap_last;
        logic        ap_next_row_early;
        logic        ap_guard_same_row;
        logic        pre_early;
        logic        ap_on_conflict;
        logic        ap_drain_open;
        logic        anre_lane;
        logic        ref_early;
        logic        pre_hold_hit;
        logic        rd_prio;
        logic [11:0] rd_prio_wr_starve;   // cycles; 0 = never
        logic [7:0]  rd_prio_wr_burst;    // write columns per hold; 0 = no cap
        logic [7:0]  rd_prio_idle;        // owner-idle cycles; 0 = never
        // BANK_PICK (mc_cmd_arb_bank)
        logic        ap_drain_armed;
        logic        ap_sibling_hold;
        logic        row_fire_stale;
        logic        dir_owns_rows;
        logic [7:0]  dir_hold_idle;       // cycles; 0 = off
        // mc_page_policy (both cores)
        logic        pp_open_drain_arm;
    } mc_sched_knobs_t;

    //=========================================================================
    // Ocelus CORE event codes (mc_monlite)
    //=========================================================================
    // The controller's internal events on the Ocelus bus: PROTOCOL_CORE
    // packets, event_code = the value below, which is also the event's bit in
    // MON_CORE_EV_EN. 0x00-0x07 are PktTypeError, 0x08-0x0F PktTypeDebug.
    // Payloads (event_data, right-aligned) are listed in mc_monlite.

    typedef enum logic [7:0] {
        MC_EV_CAL_ERR      = 8'h00,  // LPDDR2 DQ calibration error (rising)
        MC_EV_ZQ_OVERDUE   = 8'h01,  // ZQ interval expired ungranted (rising)
        MC_EV_REF_BACKLOG  = 8'h02,  // refresh backlog reached its maximum (rising)
        MC_EV_AW_RAGGED    = 8'h03,  // write burst not a whole DRAM burst: answered SLVERR
        MC_EV_RD_BEAT_LOST = 8'h04,  // read-return aligner had a beat its consumer did not take
        MC_EV_RET_ORPHAN   = 8'h05,  // return ring: a beat with no issued ticket, or an issue to an empty ring
        MC_EV_DROPPED      = 8'h06,  // events lost because the monitor bus was busy (count)
        MC_EV_INIT_DONE    = 8'h08,  // DRAM init sequence complete
        MC_EV_INIT_STATE   = 8'h09,  // init sequencer state change
        MC_EV_DIR_FLIP     = 8'h0A,  // bus direction turned (cause, batch)
        MC_EV_REFRESH      = 8'h0B,  // REF / REFpb accepted by the DFI side
        MC_EV_ZQ           = 8'h0C,  // ZQCS / ZQCL accepted
        MC_EV_PAGE_TO_PRE  = 8'h0D,  // page-policy timeout precharge accepted
        MC_EV_STORE_FULL   = 8'h0E,  // the store started refusing pushes (rising)
        MC_EV_RING_FULL    = 8'h0F   // the read-return ring went full (rising)
    } mc_event_e;

    // mc_ocelus_plane configuration and status, as the cores carry them
    // (fields map 1:1 onto the plane's cfg_* inputs / status outputs)
    typedef struct packed {
        logic        rd_enable;            // read-port monitor
        logic        wr_enable;            // write-port monitor
        logic        core_enable;          // mc_monlite (internal events)
        logic        error_enable;         // port monitors: error packets
        logic        compl_enable;         // port monitors: completion packets
        logic        timeout_enable;       // port monitors: timeout packets
        logic        threshold_enable;     // port monitors: threshold packets
        logic [15:0] timeout_us;           // no progress this long (us) -> Timeout; 0 = never
        logic [3:0]  freq_sel;
        logic [15:0] active_threshold;
        logic [31:0] latency_threshold;
        logic [15:0] axi_pkt_mask;         // bit[packet type] = 1 drops it at the port monitors
        logic [15:0] core_ev_en;           // bit[mc_event_e]
        logic [15:0] err_select;           // bit[packet type] = 1 -> the error window
        logic [31:0] base_addr;            // trace window
        logic [31:0] limit_addr;
        logic [15:0] flush_watermark;
        logic [31:0] err_base_addr;        // error window
        logic [31:0] err_limit_addr;
        logic [15:0] err_flush_watermark;
    } mc_mon_cfg_t;

    typedef struct packed {
        logic [15:0] err_rec_count;        // error records landed
        logic [15:0] rd_error_count;
        logic [15:0] wr_error_count;
        logic [15:0] rd_compl_count;
        logic [15:0] wr_compl_count;
        logic [15:0] core_error_count;
        logic [15:0] dropped_count;
    } mc_mon_stat_t;

    //=========================================================================
    // Performance counters (mc_perf_counters; Micro Architect 2026-12-09)
    //=========================================================================
    // The snapped shadows a product core hands to its PERF_* CSRs, at
    // mc_perf_counters' default widths (WIDE_W 48, CNT_W 32, OCC_W 16). A core
    // built without its <PRODUCT>_PERF_CNT parameter drives it '0.
    typedef struct packed {
        logic [47:0] cycles;
        logic [31:0] cmd_rd;
        logic [31:0] cmd_rda;
        logic [31:0] cmd_wr;
        logic [31:0] cmd_wra;
        logic [31:0] cmd_act;
        logic [31:0] cmd_pre;
        logic [31:0] row_hit;
        logic [31:0] row_empty;
        logic [31:0] row_conflict;
        logic [31:0] ar_stall;
        logic [47:0] rdq_occ_sum;
        logic [15:0] rdq_occ_max;
        logic [47:0] rd_lat_sum;
        logic [31:0] rd_lat_cnt;
    } mc_perf_stat_t;

    // Pool-age events of the per-bank FIFO store (mc_bank_fifo_store
    // age_evt_o; memory-controllers MC-058), one register behind the store's
    // own cycle: what mc_age_perf_counters accumulates.
    typedef struct packed {
        // queue depth (the Micro Architect, 2026-12-26): what depth the bank
        // queues actually use, per direction
        logic       rq_push;       // a read record entered a bank queue
        logic [5:0] rq_push_depth; // ... which already held this many entries
        logic       wq_push;       // a write record entered a bank queue
        logic [5:0] wq_push_depth; // ... which already held this many entries
        logic [5:0] rq_depth;      // entries in the deepest read bank queue
        logic [5:0] wq_depth;      // entries in the deepest write bank queue
        logic       ret_h2_at0; // the popped queue's SECOND record was at age 0 too
        logic       h2_any0;  // one or more second records (head2) at age 0
        logic       ret;      // a retirement (a bank-queue pop)
        logic       ret_at0;  // the popped head's age-0 flag was up
        logic [5:0] heads0;   // queue heads at age 0, both directions (0 .. 32)
    } mc_age_evt_t;

    // mc_age_perf_counters' snapped shadows (the PERF_AGE_* CSRs). A core
    // built without its <PRODUCT>_PERF_CNT parameter drives it '0.
    typedef struct packed {
        logic [31:0] ret;         // retirements
        logic [31:0] ret_ooo;     // ... of a head not at age 0, another head at age 0
        logic [31:0] ret_none0;   // ... with no head at age 0
        logic [31:0] ret_tie;     // ... of a head at age 0 with 2+ heads at 0
        logic [31:0] cyc_any0;    // cycles with 1+ heads at age 0
        logic [31:0] cyc_multi0;  // cycles with 2+ heads at age 0
        logic [31:0] ret_h2_0;    // retirements whose queue's second record was at age 0
        logic [31:0] cyc_h2_0;    // cycles with 1+ second records at age 0
        logic [7:0]  heads0_max;  // most heads at age 0 in a cycle
        logic [7:0]  wq_depth_max; // deepest any write bank queue got
        logic [7:0]  rq_depth_max; // deepest any read bank queue got
        logic [31:0] wq_over;     // write pushes into a queue already holding >= wr_thresh
        logic [31:0] rq_over;     // read pushes into a queue already holding >= rd_thresh
    } mc_age_perf_stat_t;

    // The command the scheduler fired, AT ITS PICK (mc_scheduler_plane
    // pick_evt_o): the main lane's accept into the release FIFO and the row
    // lane beside it. Observers that classify against the pick core's state
    // (mc_perf_counters' row outcome) read this, not the FIFO's output, which
    // trails the pick by the release delay (MC-042 review HIGH-1).
    typedef struct packed {
        logic                      vld;     // main lane accepted this cycle
        dram_op_e                  op;
        logic                      ap;      // the column's auto-precharge
        logic [MC_HEAD_BANK_W-1:0] bank;
        logic [MC_HEAD_ROW_W-1:0]  row;
        logic                      act2;    // row lane ACT this cycle
        logic                      pre2;    // row lane PRE this cycle
        logic [MC_HEAD_BANK_W-1:0] bank2;
        logic [MC_HEAD_ROW_W-1:0]  row2;
    } mc_pick_evt_t;

    //=========================================================================
    // Helpers
    //=========================================================================
    // Each return is ONE LINE, deliberately: a multi-line return expression
    // breaks yosys' frontend (the reason pumice's formal flow historically
    // had to sv2v-flatten wrappers that imported its package).

    function automatic logic is_column_op (input dram_op_e op);
        return (op == OP_RD) || (op == OP_RDA) || (op == OP_WR) || (op == OP_WRA);
    endfunction

    function automatic logic is_write_op (input dram_op_e op);
        return (op == OP_WR) || (op == OP_WRA);
    endfunction

    function automatic logic is_read_op (input dram_op_e op);
        return (op == OP_RD) || (op == OP_RDA);
    endfunction

    function automatic logic is_refresh_op (input dram_op_e op);
        return (op == OP_REF) || (op == OP_REFPB);
    endfunction

    function automatic logic has_auto_pre (input dram_op_e op);
        return (op == OP_RDA) || (op == OP_WRA);
    endfunction

    function automatic logic is_zq_op (input dram_op_e op);
        return (op == OP_ZQCS) || (op == OP_ZQCL);
    endfunction

endpackage : mc_common_pkg

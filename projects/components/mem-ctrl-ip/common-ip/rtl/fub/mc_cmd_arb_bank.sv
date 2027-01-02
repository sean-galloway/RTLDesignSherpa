// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_cmd_arb_bank
// Purpose: Per-bank pick core for the scheduler plane (mem-ctrl recovery
//          Phase 2, plan docs/superpowers/plans/2026-10-21-mem-ctrl-recovery.md
//          section 2.2). Consumes the storage-plane's REGISTERED per-bank head
//          records ({head, 2nd} per direction and bank, mc_head_rec_t) and
//          the bank/global timers, and issues one DRAM command per cycle.
//
//   Three stages, every stage fed by flops only:
//
//     records, timers ──► DECODE (per pair)  ──► r_req/r_op[16]
//                         ARBITER (RR + dir)  ──► r_win {vld, pair, op}
//                         FIRE (live gate)    ──► cmd_* / evt_* / commit / issue
//
//   pair p = 2*bank + dir (dir 0 = read, 1 = write).
//
//   DECODE classifies each pair's candidate against the bank it owns:
//   row hit -> COL, open row + miss -> PRE, closed -> ACT, each gated by the
//   timer's advisory lookahead (safe_*_la, LA = this pipe's depth = 2) so a
//   request lands at the fire stage exactly when the live gate opens.
//
//   ARBITER: round-robin rotor over the request bits, with the aging flag as
//   a priority overlay, an ACT/PRE-vs-column alternation (after a row command
//   prefer columns, after a column prefer row commands, so one bank's ACT
//   stream interleaves with another's columns) and a direction register that
//   keeps columns in one direction until that direction runs dry or a batch
//   limit is hit. The request register lags a fire by one cycle, so the
//   search starts past the effective winner's pair (its own request is
//   stale in the fire cycle). The winner is a PAIR INDEX plus op class --
//   the payload is not in this loop, and nothing in the loop reads a
//   record. The write sink is one register-only predicate from the CAM (its
//   own accept condition), gated here and re-checked at fire.
//
//   FIRE is the JEDEC authority: it re-reads the LIVE safe_* bits for the
//   winner's bank, the live row-active bit, the forward tCCD counter, the
//   direction turnarounds and the refresh / tRFC demand blocks. A winner
//   that is waiting on a timer HOLDS: the hold decision selects, at the
//   winner register's D input, between the current winner, the register-
//   only speculation below and the arbiter's fresh pick, so the fire stage
//   reads the effective winner from flops (one register set since
//   2026-11-08; it was three, resolved by a mux in front of the fire
//   stage). The oldest requester fires first (no walk under tCCD), and
//   nothing in the fire cone reaches a register's load enable: the fire
//   cone ends in D inputs only (winner, stale mask, rotor, shadow, hint,
//   timers).
//   A winner whose class no longer applies, or that is demand-blocked, is
//   released and re-arbitrated; the decode re-presents it.
//
//   Two mechanisms make the dependent hops land on the JEDEC floor:
//
//   * Pop shadow. The record lags the backend by one cycle (contract), so in
//     the cycle after a column fires the record still shows the popped head.
//     The fire stage remembers the pair (one-hot) whose column it just fired;
//     that pair is served from its 2nd record for the cycle. That is what
//     sustains one column per cycle on a single bank -- and it is why the
//     fire stage re-checks the candidate's hit: the entry it fires may be
//     two pops past the one the decode classified. The hit itself rides in
//     the record (classified at the storage edge against the registered row
//     image, one cycle stale) and is ANDed with the live safe bits here.
//
//   * Next-op hint. A fire tells the arbiter what the same pair wants next
//     (ACT -> COL, PRE -> ACT, last-of-row COL -> PRE) one cycle before the
//     decode can see the fire in the timers. The hint is only raised when the
//     hop's timer is within the pipe depth (t <= LA); longer hops are landed
//     by the lookahead decode itself, and a hop shorter than the pipe (t < LA)
//     loads the winner register directly so it fires next cycle. Without the
//     hint every hop pays one cycle of pipeline latency (gap 9 vs the floor
//     of 6 on col_major reads).
//
//   Maintenance, refresh (drain PREs then the all-idle grant, the tRFC and
//   refresh-episode demand blocks, the read-return window), init passthrough
//   and ZQ are lifted verbatim from the retired mc_bank_sched; they were
//   bought with the MC-003 debugging and are not redesigned here.
//
//   CLOSE_ON_DRAIN is exact: a column carries auto-precharge when no same-row
//   entry (schedulable or still filling) sits behind it in its bank.
//
//   DUAL_ISSUE row lane (memory-controllers MC-014, 2026-11-12). The one
//   command slot per MC cycle was measured as granite's ceiling on the
//   bank-parallel miss families: eight columns plus one ACT per burst through
//   one slot, the plane firing in 97 percent of cycles (MC-013). The lane is
//   a second winner register, ROW commands only (a demand ACT or PRE), picked
//   from the same registered request set beside the main winner and fired
//   beside a main-lane COLUMN only -- never beside a main-lane row, refresh,
//   init or maintenance command, never into an idle main slot (the FR-FCFS
//   core's lane may fire alone; this one may not, so that the lane adds
//   nothing to the plane's command-valid cone, which was the binding path
//   at 100 MHz with it in: sys100 2026-11-12), never to the main winner's
//   bank, so a word carries one row command at most and tRRD / tFAW still see
//   one ACT per cycle. Rules, all mirrored from the FR-FCFS core's lane
//   (mc_cmd_arb_frfcfs, pumice TASK-047):
//     * rideable = a row request whose bank has no column request (the
//       stale-masked set); ACT before PRE, the age tie-break and the rotor
//       inside the class. The main winner's bank is kept out at the FIRE
//       (the clash term), not at the pick: the pick reads the request
//       registers alone, so it is as short as the main pick's own cone
//       (the sys100 builds of 2026-11-12). The main select treats
//       "a row can ride" as "after a row command": it keeps taking columns,
//       so a rideable row no longer costs a column slot. A row that cannot
//       ride (its bank has columns, or there is no column to ride beside)
//       still takes the main slot as before.
//     * the lane's pair is stale-masked for its whole life in the lane and
//       the cycle after its fire, exactly as a main-lane row command is.
//     * it HOLDS on a timer (class still applies, lookahead within the pipe)
//       and is RELEASED otherwise; the decode re-presents it. A lane fire
//       raises the pair's next-op hint when the main lane raised none that
//       cycle (one hint register); otherwise the lookahead decode lands it.
//     * DUAL_ISSUE = 0 is bit-identical to the single-issue core (the
//       equivalence proof in formal/mc_common/mc_cmd_arb_bank); dual_issue_en_i
//       is the runtime enable on a DUAL_ISSUE build.
//
//   RESTART_QUIESCE (gabbro TASK-001). A runtime init restart drops
//   init_done_i with the controller live: rows open, columns queued. With the
//   knob on, while init_done_i is low
//     * no demand command fires (ACT / column / demand PRE, the timeout PRE,
//       and so the row lane, which rides only beside a column) -- the
//       override path was always gated on init_done, the demand path was not;
//     * when the init sequencer has no command this cycle, the override closes
//       every open bank with a PRE through the normal path (the refresh
//       drain's close, one bank per cycle, at its tRAS / tRTP / tWR), so the
//       bank timers clear their row image with the device: DDR3 init sends no
//       PREA, and RESET# closes every bank behind the timers' back.
//   At power-up nothing is open and nothing is queued, so both are no-ops
//   there. The init sequencer (mc_xddr3_init_sequencer RESTART_QUIESCE) holds
//   RESET# until every bank is closed. 0 = bit-identical (formal equiv).
//
//   RECORD LOCK (REC_LOCK, memory-controllers MC-043; design
//   common-ip/docs/mc_record_store.md section 5). On the record store a
//   candidate is a RECORD: the part of one AR / AW in one page chunk, issued
//   one burst per column and stepped in place (it pops only at its last
//   burst). Round 10 measured the pick handing out columns one at a time,
//   alternating pairs (search past the fired pair, :w_rotor_eff), about 6 500
//   single-column runs against the per-entry arbiter's 1 240 eight-column
//   runs. With the lock a record streams:
//     * the next search starts AT the pair whose record keeps going (the
//       registered r_lk_* below, decided at the fire from the record's left);
//     * the COL -> COL speculation fires for that record whatever else
//       requests, so one record issues one column per cycle at tCCD 1;
//     * the row lane keeps opening other banks' rows beside those columns;
//     * a column needs the record's COLOK (the read CAM's same-id gate); a
//       gated record is still a row candidate (ACT / PRE);
//     * no column of a record with a burst behind it carries auto-precharge,
//       under any page policy.
//   The lock ends at the record's last burst, the direction batch cap (when
//   the other direction has a column), an aged request elsewhere, refresh /
//   maintenance, and the MC-037 streak cap (rec_lock_brk_i). Another pair's
//   column therefore waits at most min(the record's remaining run, fair_cap,
//   batch cap) columns plus the pipe.
`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_cmd_arb_bank
    import mc_common_pkg::*;
#(
    parameter int NUM_RANKS   = 1,
    parameter int NUM_BANKS   = 8,
    parameter int ROW_WIDTH   = 14,
    parameter int COL_WIDTH   = 10,
    parameter int NUM_ENTRIES = 8,
    parameter bit HAS_ZQ      = 1'b0,
    parameter bit CLOSE_ON_DRAIN = 1'b1,
    // AP_DRAIN_ARMED (memory-controllers MC-034): under the runtime page
    // policy (ap_mode_en_i) a column ALSO auto-precharges where the policy's
    // predictor has armed its bank (drain_close_ok_i) and no same-row entry
    // is live behind it in either direction -- the FR-FCFS core's close on
    // the last visible column (pumice CLAUDE.md, TASK-044). Own direction:
    // the record's behind_same_row; other direction: its head's hit (exact
    // with HIT_FIRST records, where a bank's head is a hit whenever any of
    // its entries is). 0 = the policy's ap_close_i alone, bit-identical.
    parameter bit AP_DRAIN_ARMED = 1'b0,
    // DRAIN_CLOSE_ARMED (pumice ISSUE-029): with the runtime page policy OFF
    // (ap_mode_en_i = 0, page mode 0 "build default"), the close-on-drain
    // auto-precharge ALSO needs the policy's predictor to have armed the bank
    // (drain_close_ok_i) -- the FR-FCFS core's rule. Without it every drained
    // bank closed: a page-hit stream spread across banks through the CAM never
    // shows a same-row entry behind a column, so every burst auto-precharged
    // and the next one to the bank paid ACT + tRCD (the write ceiling stalled
    // W 328 cycles at the board geometry, 256 ACTs for 256 bursts against the
    // per-entry arbiter's 8). 0 = bit-identical.
    parameter bit DRAIN_CLOSE_ARMED = 1'b0,
    // AP_SIBLING_HOLD (memory-controllers MC-034): a close-page auto-precharge
    // (the runtime policy's ap_close_i, or the build PAGE_POLICY_CLOSE) is
    // withheld while a same-row entry is live behind the column in either
    // direction (the same two terms as AP_DRAIN_ARMED). The FR-FCFS core's
    // close carries the same !sibling term (w_ap_sibling); without it a
    // close-page col_major stream here paid an ACT + AP per column (2048 ACTs
    // for 2048 AxLEN-4 columns against FR-FCFS's 519). 0 = bit-identical.
    parameter bit AP_SIBLING_HOLD = 1'b0,
    // ROW_FIRE_STALE (memory-controllers MC-034): a main-lane row command (ACT /
    // PRE) marks its pair stale for the next cycle too. The pair's registered
    // request still shows the row command the cycle after the fire (the bank
    // state and the decode lag it by one more cycle than the pick-time mask
    // covers), and the row lane loaded it there, failed it the cycle after and
    // re-picked: on an ACT-per-column stream (bank_interleave, AxLEN 8) the
    // lane fired every other cycle and the main lane spent one column slot in
    // four on an ACT -- 0.75 of the FR-FCFS core. 0 = bit-identical.
    parameter bit ROW_FIRE_STALE = 1'b0,
    parameter int MAINT_EXTRA_WIDTH = 1,
    // Pipeline depth decode -> fire; the bank timers' BANK_LA must equal it.
    parameter int LA          = 2,
    // Hold REF out of an open read-return window (the DFI aligner's modulo
    // framing has no resync; granite MC-003 2026-10-15). Off by default: a
    // continuous read stream would postpone refresh without bound (pumice
    // refresh_credit at the board geometry saw 2 REFs across a demand
    // stretch), and pumice's DFI plane has run REF into open windows under
    // the FRFCFS core since 2026-09 without a mis-framed beat.
    parameter bit REF_WAIT_RD_RETURN = 1'b0,
    // 0 = no stall-cause counters (the eight 32-bit stall_*_o outputs read 0). They feed the
    //     STALL_* CSRs; an integration without those registers leaves them unconnected.
    parameter bit HAS_STALL_STATS = 1'b1,
    // (The tRFC / tZQCS recovery counters are the CSR width, 16 bits: every
    // programmed value is enforced in full. The RFC_W knob that narrowed them
    // saturated a value above its range to the maximum, i.e. enforced the
    // window SHORTER than programmed, and was retired with memory-controllers
    // ISSUE-010; the width cost 8 flops per counter.)
    // Direction ownership of the banks (granite TASK-003, 2026-11-01). Both
    // directions share banks with conflicting rows in a mixed load, and the
    // char proxy's mixed window locked into one bank per direction run: at
    // every flip the current direction still had heads queued (8 of them),
    // none requesting -- one bank held open by the other direction's row
    // (the PRE courtesy below withholds the close while the other direction's
    // head hits it), the other a few cycles short of its ACT lookahead after
    // its own auto-precharge. The bus turned round (tRTW ~21 + tWTR 5) for a
    // close + open of ~4, 2043 times: 140.8 MB/s against 197 in the other
    // state, and which state the window took depended on the refresh phase.
    //   DIR_OWNS_ROWS 1: the courtesy is lifted for the direction that holds
    //     the bus (r_dir): its miss may close the other direction's row --
    //     until the batch cap. From the cap on the courtesy holds again, so
    //     the owner cannot keep closing a row the waiting direction has just
    //     opened for the column that would flip the bus. (Handing the lift
    //     to the waiting direction at the cap instead cost the mixed window
    //     12-31 MB/s and changed nothing else.)
    //   DIR_HOLD_IDLE N > 0: the direction register also holds while the
    //     current direction has a queued head in any bank, for at most N
    //     cycles without a command of its own, so a head waiting out tRP /
    //     its lookahead keeps the run. 0 = off. The batch cap still bounds a run.
    // Both on (N = 8), proxy mixed window at five refresh phases: 510-535
    // MB/s total against 394-403, no low state.
    parameter bit DIR_OWNS_ROWS = 1'b0,
    parameter int DIR_HOLD_IDLE = 0,
    // Read-priority direction register (memory-controllers MC-024, priced in
    // the SKU model first: char_results/model_mc024_read_priority_2026-11-24.md).
    // A runtime mode of the register above, selected by rd_prio_en_i:
    //   - a read hold has no batch cap;
    //   - a write hold is capped at wr_burst_i columns (0 = no cap);
    //   - the register also leaves the reads for the writes on WRITE
    //     STARVATION: a write head queued wr_starve_i cycles with no write
    //     column fired (0 = never). The flag is registered off a saturating
    //     counter, so the compare sits in its own cycle.
    // Everything else -- the leftover rule, the cross-direction fire, the
    // drain flip, the hold-idle, the ownership courtesy -- is the symmetric
    // register's. rd_prio_en_i = 0 is today's register bit for bit.
    // 0 = not built: the counter is elided and the mode inputs are unused.
    parameter bit HAS_RD_PRIO = 1'b0,
    // The row lane (see the header). 0 = single issue, bit-identical.
    parameter bit DUAL_ISSUE = 1'b0,
    // Runtime-restart quiesce (see the header). 0 = the core before the knob.
    parameter bit RESTART_QUIESCE = 1'b0,
    // RUNTIME_POLICY_KNOBS (scoria TASK-012): CLOSE_ON_DRAIN, AP_DRAIN_ARMED,
    // AP_SIBLING_HOLD, ROW_FIRE_STALE, DIR_OWNS_ROWS and DIR_HOLD_IDLE come
    // from knobs_i instead of the parameters (changed only while the core is
    // quiescent; mc_scheduler_plane latches it so). The read-priority mode was
    // already runtime (rd_prio_en_i). 0 = bit-identical, knobs_i unread.
    parameter bit RUNTIME_POLICY_KNOBS = 1'b0,
    // The head-record CAM store (scoria TASK-013, mc_bank_head_records
    // HEAD_EXACT; the lookup lanes since pumice TASK-063 are CAM_LOOKUP):
    //   EXACT_REC: the records carry no one-cycle lag (a pop is already gone
    //     the cycle after its fire), so the pop shadow is not built: the
    //     candidate is always the head record (cand_second_o reads 0).
    //   CAM_LOOKUP (pumice TASK-063, was HIT_REC): the CAM lookups consumed,
    //     a bit mask over mc_common_pkg MC_LU_*, read from the store's lookup
    //     lanes (wr_lu_i / rd_lu_i [kind][bank]). Each kind's consumer is one
    //     override of the pair candidate below; nothing else in the core
    //     reads the lanes.
    //     MC_LU_ROW_HIT: FR-FCFS inside the bank. When a pair's head is not a
    //     row hit (and is not age-exceeded, the starvation bound) and the
    //     bank has a younger row hit, that entry is the pair's candidate -- a
    //     column instead of a PRE. The hit is the record's (the registered
    //     row image, one cycle stale, like the head's) and the fire stage
    //     re-qualifies it against the live bank timers as it does the head's.
    //     On a lagged store (EXACT_REC 0) the lane still shows the fired
    //     entry the next cycle: a column fired from a lookup lane leaves the
    //     pair with NO candidate for that one cycle (r_shadow_lu) -- the pop
    //     shadow's head2 could be that very entry.
    //   0 / '0 = bit-identical.
    parameter bit EXACT_REC = 1'b0,
    parameter logic [MC_LU_N-1:0] CAM_LOOKUP = '0,
    // DIR_ADAPT (pumice TASK-063): an ADAPTIVE read / write switch in place of
    // "turn the moment the current direction has no column pending" (the
    // rule that turned the bus 97 times in a concurrent cell where FR-FCFS
    // turned 10) and of a fixed DIR_HOLD_IDLE. Ported from FR-FCFS's
    // RD_PRIO register (mc_cmd_arb_frfcfs, BUG-007 gap 4) and its write-drain
    // watermarks: the bus leaves the current direction only when the other
    // side has work AND one of
    //   - the current direction is DRY (no schedulable head in any bank);
    //   - it is STALLED: no column of its own for max(dir_idle_i, the
    //     turnaround the switch would cost -- tRTW leaving reads, tWTR
    //     leaving writes) cycles, so a direction still productive, or only
    //     waiting less than a turnaround, keeps the bus;
    //   - the other side STARVES: it has waited dir_starve_i cycles with no
    //     column (the store's age_exceed flag is NOT a term: it is the
    //     per-bank reorder bound, short, and set on the waiting direction's
    //     heads almost at once -- as a switch term it turned the bus 58 times
    //     in the concurrent col_major_interleaved cell, proxy 2026-12-06);
    //   - write PRESSURE (reads holding): the write queue depth (schedulable
    //     head + head2 records over all banks, the same on the CAM and the
    //     FIFO store) reached dir_wr_hi_i; the writes then keep the bus,
    //     drain style, until it falls to dir_wr_lo_i;
    //   - the write hold's batch cap (the existing dir_batch_max /
    //     wr_burst) with no write pressure left.
    // And the owner, BLOCKED (no column of its own for dir_close_i cycles),
    // may close a row the other direction holds open, where the precharge
    // courtesy (no PRE on a row the other side's head hits) would otherwise
    // park it behind that row until the stall term turned the bus. That was
    // the 64-column run on concurrent col_major_interleaved: the injector's
    // 8-burst window wraps to bank 0 after one bank pass (8 banks x 8
    // columns), the waiting side has opened bank 0 for its queued hits, and
    // the owner's only heads (banks 0 / 1) are misses on those rows -- 58
    // turns where FR-FCFS, whose owner closes such a row, turned 10.
    // dir_close_i = 0 closes at once (FR-FCFS's ownership; the measured best
    // on that cell: 9 turns, 0.98x, where 1 / 2 / 4 idle cycles turned 19).
    // Every threshold is a runtime input (the controller's CSRs);
    // dir_adapt_en_i = 0 runs the register as before. Every term is a flop or
    // a registered compare. 0 = not built, bit-identical.
    parameter bit DIR_ADAPT = 1'b0,
    // REC_LOCK (memory-controllers MC-043, the record store; see "RECORD
    // LOCK" in the header): the candidates are RECORDS (mc_bank_head_records
    // RECORD), whose per-slot facts arrive on rd/wr_slot_x_i (the CAM's
    // flops, mc_common_pkg MC_HX_*) and are read by the candidate's slot. A record streams: after a column of a record
    // with more bursts the next search starts at the SAME pair, the COL -> COL
    // speculation fires for it whatever else requests, a column needs the
    // record's COLOK (the read same-id gate) and no column with MORE carries
    // auto-precharge. Needs EXACT_REC. 0 = not built, bit-identical (the
    // extension inputs and rec_lock_brk_i are unread).
    parameter bit REC_LOCK = 1'b0,
    // GATED_ROW (memory-controllers MC-051; its store, mc_dir_fifo_store, is archived): a
    // record's `gated` bit makes it a ROW candidate only (ACT / PRE, never a
    // column) without the record store's REC_LOCK machinery. The store's
    // bank-prepare register is such a record. The fire, the COL -> COL
    // speculation and the request stage read it through w_cok (as REC_LOCK's
    // COLOK); the decode reads w_cgs = !gated || gsoon, so the record right
    // behind an in-order head decodes its column ahead and fires the cycle
    // after the head's, once its exact record is the head. Needs EXACT_REC
    // (the store's records are post-edge). 0 = the bit is unread,
    // bit-identical.
    parameter bit GATED_ROW = 1'b0,
    // LANE_AGED (memory-controllers MC-058): the row lane's tie-break reads
    // the aged set (r_aged). The lane shares the main row select's rotor and
    // does not see its winner, so with ages on both pick the same aged ACT and
    // the lane, barred from the winner's bank, never fires (model: lane ACTs
    // 723,600 -> 0 on bank_interleave col_major_bl8). 0 = the lane takes only
    // the oldest-read-ACT term (r_oact, REC_LOCK builds) and round-robins
    // otherwise. 1 = as before.
    parameter bit LANE_AGED = 1'b1,
    // PRE_COURTESY_AGED (MC-058): the store's age_exceed lifts the PRE
    // courtesy (a miss holds its close while the other direction hits the
    // open row). On a store whose aged flag is the oldest-first tie-break
    // (granite's pool age at age_thresh 1) every oldest head is "aged", so the
    // courtesy is gone and the oldest miss closes rows the other streams use
    // (concurrent col_major_bl8: demand PRE 12 -> 1,568, 356 -> 154 MB/s).
    // 0 = the courtesy ignores age; the direction register's batch cap
    // (k_dir_owns_rows) still bounds the wait. 1 = as before.
    parameter bit PRE_COURTESY_AGED = 1'b1,

    parameter int RKW  = (NUM_RANKS > 1) ? $clog2(NUM_RANKS) : 1,
    parameter int BKW  = $clog2(NUM_BANKS),
    parameter int PTRW = (NUM_ENTRIES > 1) ? $clog2(NUM_ENTRIES) : 1
) (
    input  logic                      aclk,
    input  logic                      aresetn,
    input  page_policy_e              page_policy_i,
    input  logic                      dual_issue_en_i,   // DUAL_ISSUE runtime enable
    // RUNTIME_POLICY_KNOBS: the policy knobs (unread otherwise)
    input  wire mc_sched_knobs_t      knobs_i = '0,
    // RESTART_QUIESCE runtime enable (default on: a RESTART_QUIESCE build
    // that leaves it open behaves as before)
    input  wire logic                 restart_quiesce_en_i = 1'b1,

    // ---- runtime page policy (mc_page_policy): per-bank auto-precharge
    //      override and the background idle-timeout close request ----------
    input  logic                      ap_mode_en_i,
    input  logic [NUM_BANKS-1:0]      ap_close_i,
    // hybrid (page mode 4): the close-on-drain auto-precharge applies on a
    // KNOWN conflict (a different row queued behind the column) always, and
    // on an empty queue only where the page policy's per-bank history allows
    // it (drain_close_ok_i: the bank's rows have been short and followed by a
    // different row, and no close there has re-opened the same row since)
    input  logic                      ap_conflict_only_i,
    input  logic [NUM_BANKS-1:0]      drain_close_ok_i,
    // REC_LOCK (MC-043 B1): the bank is NOT drained -- a live record of it is
    // held back by the streak-cap batch, or a request for its open row waits
    // at the record insert (a full store). Registered (mc_scheduler_plane).
    // Close-on-drain does not close such a bank's row. 0 = as before
    input  wire logic [NUM_BANKS-1:0] drain_hold_i = '0,
    input  logic                      timeout_pre_req_i,
    input  logic [BKW-1:0]            timeout_pre_bank_i,

    // ---- storage-plane per-bank head records (registered contract) -------
    input  mc_head_rec_t [NUM_BANKS-1:0] wr_head_i,
    input  mc_head_rec_t [NUM_BANKS-1:0] wr_head2_i,
    input  mc_head_rec_t [NUM_BANKS-1:0] rd_head_i,
    input  mc_head_rec_t [NUM_BANKS-1:0] rd_head2_i,
    // CAM_LOOKUP: the store's lookup lanes [kind][bank] (unread otherwise)
    input  wire mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] wr_lu_i = '0,
    input  wire mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] rd_lu_i = '0,
    // DIR_ADAPT: the runtime switch policy (unread otherwise; see DIR_ADAPT)
    input  wire logic                 dir_adapt_en_i = 1'b0,
    input  wire logic [5:0]           dir_wr_hi_i    = '0,   // write depth (head records) to force the writes; 0 = off
    input  wire logic [5:0]           dir_wr_lo_i    = '0,   // ... and to release them
    input  wire logic [7:0]           dir_idle_i     = '0,   // own-column drought before the switch (at least the turnaround)
    input  wire logic [11:0]          dir_starve_i   = '0,   // the other side's wait bound; 0 = off
    input  wire logic [3:0]           dir_close_i    = '0,   // own-column drought after which the owner may close the other side's open row
    input  wire logic                 dir_close_excl_i = 1'b0, // ... and only while it has no column request in any bank
    input  wire logic [7:0]           dir_t_rtw_i    = '0,   // turnaround costs: leaving reads ...
    input  wire logic [7:0]           dir_t_wtr_i    = '0,   // ... and leaving writes
    // ---- REC_LOCK: the record CAMs' per-slot facts, flops (mc_common_pkg
    //      MC_HX_*: left > 1, left > 2, the read same-id gate open; a write
    //      CAM ties COLOK 1), read like the payload, by the candidate's slot;
    //      and the streak-cap break (mc_scheduler_plane: its MC-037 block
    //      changes at the next edge) ----
    input  wire logic [NUM_ENTRIES-1:0][MC_HX_W-1:0] rd_slot_x_i = '0,
    input  wire logic [NUM_ENTRIES-1:0][MC_HX_W-1:0] wr_slot_x_i = '0,
    input  wire logic                 rec_lock_brk_i = 1'b0,
    // ---- command payload by slot (2026-10-24) -----------------------------
    // The records name a slot; the row and column of the command come from
    // the backend's slot fields through ONE lookup per direction here, not
    // from every head record. Materialising row + col in 32 records was the
    // bulk of both storage backends on the board (report 5.11): the record's
    // own row/col fields are no longer read by this core.
    input  logic [NUM_ENTRIES*ROW_WIDTH-1:0] wr_slot_row_i,
    input  logic [NUM_ENTRIES*COL_WIDTH-1:0] wr_slot_col_i,
    input  logic [NUM_ENTRIES*ROW_WIDTH-1:0] rd_slot_row_i,
    input  logic [NUM_ENTRIES*COL_WIDTH-1:0] rd_slot_col_i,

    // ---- storage commit / issue handshake --------------------------------
    // Write sink room, the CAM's own accept condition (registers only, no
    // commit_valid and no drain-pop term). Used twice: the arbiter gates write
    // column requests on it so a pick is never made into a full drain queue,
    // and the fire stage re-checks it so two write columns picked back to
    // back into one slot of room can never put a WR into the command FIFO
    // that the CAM refused (a DRAM write whose data never drains). An earlier
    // split "ready if the current winner commits now / if it does not" was
    // pessimistic whenever the held winner was a write column blocked by a
    // timer: it assumed that winner would commit, gated every other request,
    // and cost one cycle per burst on the write ceiling (fires every 5
    // cycles at tCCD 4).
    input  logic                      wr_commit_ready_now_i,
    output logic                      wr_commit_valid_o,
    output logic [PTRW-1:0]           wr_commit_slot_o,
    input  logic                      rd_issue_ready_i,
    output logic                      rd_issue_valid_o,
    output logic [PTRW-1:0]           rd_issue_slot_o,
    // REC_LOCK (MC-043 hop bubble): per read CAM slot, an ACT for the slot's
    // row FIRED (main or row lane) within the last two cycles -- its row is
    // opening and the record's own hit bit has not shown yet (c27: it was
    // "an ACT is requested", which let successors starve that ACT)
    output logic [NUM_ENTRIES-1:0]    rd_opening_o,
    // The column the fire stage holds this cycle, whether or not it fires,
    // as COORDINATES: direction (a write / read column), bank, and which of
    // that bank's two head records (cand_second_o = the shadow). All pick
    // registers (the held/picked pair and class, r_shadow). The commit /
    // issue slot is always that record's slot; the FIFO store resolves the
    // coordinates against its own registered record flags and skips the
    // slot in its merge searches, so the merge admission never waits on the
    // timer-qualified fire, and no record slot makes the store -> pick ->
    // store round trip (granite TASK-003, 2026-10-30: the live commit in the
    // merge search cost -1.6 ns at 100 MHz, the candidate SLOT -0.3).
    output logic                      wr_commit_cand_o,
    output logic                      rd_issue_cand_o,
    output logic [BKW-1:0]            cand_bank_o,
    output logic                      cand_second_o,

    // ---- init passthrough ----
    input  logic                      init_done_i,
    input  logic                      init_cmd_valid_i,
    input  dram_op_e                  init_cmd_op_i,
    input  logic [BKW-1:0]            init_cmd_bank_i,
    input  logic [ROW_WIDTH-1:0]      init_cmd_row_i,

    // ---- refresh ----
    input  logic                      refresh_req_i,
    input  logic                      refresh_drain_i,
    input  logic                      refresh_kind_i,
    input  logic [BKW-1:0]            refresh_bank_i,
    output logic                      refresh_grant_o,
    input  logic [15:0]               t_rfc_i,
    input  logic [7:0]                t_rfc_pb_i,

    // ---- read-return busy from DFI plane (keeps REF out of open return window)
    input  logic                      rd_ret_busy_i,

    // ---- ZQ (present when HAS_ZQ=1) ----
    input  logic                      zq_req_i,
    output logic                      zq_grant_o,
    input  logic [15:0]               t_zqcs_i,

    // ---- generic maintenance ----
    input  logic                      maint_req_i,
    output logic                      maint_grant_o,
    input  dram_op_e                  maint_op_i,
    input  logic [BKW-1:0]            maint_bank_i,
    input  logic [ROW_WIDTH-1:0]      maint_row_i,
    input  logic [COL_WIDTH-1:0]      maint_col_i,
    input  logic [MAINT_EXTRA_WIDTH-1:0] maint_extra_i,
    input  logic                      maint_busy_i,
    // the bus must stay quiet: no command at all, REF included (the LPDDR2
    // tZQCS / tZQCL hold after a ZQ MRW, JESD209-2F Figures 87 and 88 note 1;
    // memory-controllers ISSUE-023). maint_busy_i blocks demand only.
    input  logic                      maint_hold_i,

    // ---- per-bank readiness: live (fire) and lookahead (decode) ----------
    input  logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_act_ready_i,
    input  logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_rdwr_ready_i,
    input  logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_pre_ready_i,
    input  logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_act_ready_la_i,
    input  logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_rdwr_ready_la_i,
    input  logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_pre_ready_la_i,
    // (no open-row input: the row hit rides in the record, classified at the
    //  storage edge against the timers' registered image)
    input  logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_row_active_i,

    // ---- global readiness ----
    input  logic [NUM_RANKS-1:0]      tfaw_ok_i,
    input  logic [NUM_RANKS-1:0]      trrd_ok_i,
    input  logic                      twtr_ok_i,
    input  logic                      trtw_ok_i,
    // Raw tCCD for the forward column-spacing counter (same accounting as
    // the FRFCFS core's r_tccd_fwd; the flopped tccd_ok window carries a +1
    // lag a pick==fire core would eat as real spacing).
    input  logic [7:0]                t_ccd_i,
    // Hop timers, for hint eligibility only (hint iff t <= LA).
    input  logic [7:0]                t_rcd_i,
    input  logic [7:0]                t_rp_i,
    input  logic [7:0]                t_wr_i,
    input  logic [7:0]                t_rtp_i,

    // ---- policy: consecutive columns in one direction while the other
    //      direction has column requests (0 = unlimited) ----
    input  logic [7:0]                dir_batch_max_i,
    // ---- read-priority mode (HAS_RD_PRIO builds; static CSRs) ----
    input  logic                      rd_prio_en_i,     // 1 = the read-priority register
    input  logic [11:0]               wr_starve_i,      // write-starvation bound, cycles (0 = never)
    input  logic [7:0]                wr_burst_i,       // write hold cap, columns (0 = none)

    // ---- event strobes to bank + global timers ----
    output logic                      evt_act_o,
    output logic                      evt_rd_o,
    output logic                      evt_wr_o,
    output logic                      evt_pre_o,
    output logic                      evt_ap_o,
    output logic [RKW-1:0]            evt_rank_o,
    output logic [BKW-1:0]            evt_bank_o,
    output logic [ROW_WIDTH-1:0]      evt_row_o,

    // ---- command push (scheduler -> DFI command FIFO) ----
    output logic                      cmd_valid_o,
    output logic                      cmd_timeout_pre_o,   // the PRE is the policy's timeout close (BUG-030)
    input  logic                      cmd_ready_i,
    output dram_op_e                  cmd_op_o,
    output logic [RKW-1:0]            cmd_rank_o,
    output logic [BKW-1:0]            cmd_bank_o,
    output logic [ROW_WIDTH-1:0]      cmd_row_o,
    output logic [COL_WIDTH-1:0]      cmd_col_o,
    output logic                      cmd_ap_o,
    output logic [MAINT_EXTRA_WIDTH-1:0] cmd_extra_o,
    // ---- DUAL_ISSUE row lane: fires this cycle beside the command above
    //      (or alone, cmd_valid_o low), always to another bank; constant 0
    //      without the lane ----
    output logic                      row2_act_o,
    output logic                      row2_pre_o,
    output logic [BKW-1:0]            row2_bank_o,
    output logic [ROW_WIDTH-1:0]      row2_row_o,

    // ---- stall-cause attribution ----
    output logic [31:0]               stall_bp_o,
    output logic [31:0]               stall_refresh_o,
    output logic [31:0]               stall_turnaround_o,
    output logic [31:0]               stall_tccd_o,
    output logic [31:0]               stall_actlimit_o,
    output logic [31:0]               stall_banktimer_o,
    output logic [31:0]               stall_noreq_o,
    output logic [31:0]               stall_zq_o,

    // ---- direction debug (mc_monlite MC_EV_DIR_FLIP; unconnected = pruned) ----
    output logic                      dbg_dir_flip_o,   // the direction turned last cycle (one cycle)
    output logic                      dbg_dir_o,        // current direction, 1 = write
    output logic [1:0]                dbg_dir_cause_o,  // why it turned: 0 old-direction fire, 1 drained, 2 batch cap, 3 write starvation
    output logic [7:0]                dbg_dir_batch_o   // column ops in the batch that ended
);

    // ---- effective policy knobs: the parameters, or knobs_i (RUNTIME_POLICY_KNOBS) ----
    logic k_close_on_drain, k_ap_drain_armed, k_ap_sibling_hold, k_row_fire_stale, k_dir_owns_rows;
    assign k_close_on_drain  = RUNTIME_POLICY_KNOBS ? knobs_i.close_on_drain  : CLOSE_ON_DRAIN;
    assign k_ap_drain_armed  = RUNTIME_POLICY_KNOBS ? knobs_i.ap_drain_armed  : AP_DRAIN_ARMED;
    assign k_ap_sibling_hold = RUNTIME_POLICY_KNOBS ? knobs_i.ap_sibling_hold : AP_SIBLING_HOLD;
    assign k_row_fire_stale  = RUNTIME_POLICY_KNOBS ? knobs_i.row_fire_stale  : ROW_FIRE_STALE;
    assign k_dir_owns_rows   = RUNTIME_POLICY_KNOBS ? knobs_i.dir_owns_rows   : DIR_OWNS_ROWS;
    // RESTART_QUIESCE active: the build knob and its runtime enable
    // knobs_i fields the other core reads (and all of it at RUNTIME_POLICY_KNOBS 0)
    wire _unused_knobs = &{1'b0, knobs_i};
    logic w_rq_en;
    assign w_rq_en = RESTART_QUIESCE && restart_quiesce_en_i;

    localparam int RK0   = 0;
    localparam int LA_SHORT = (LA > 0) ? LA - 1 : 0;   // a hop this short bypasses the arbiter register
    localparam int NPAIR = 2*NUM_BANKS;
    localparam int PAIRW = (NPAIR > 1) ? $clog2(NPAIR) : 1;

    // op classes carried through the pipe (not dram_op_e: AP is decided at fire)
    typedef enum logic [1:0] { CL_NONE = 2'd0, CL_ACT = 2'd1, CL_COL = 2'd2, CL_PRE = 2'd3 } cls_e;

    // ======================================================================
    // Stage 0: candidates and hits (combinational, flops in: records,
    // timer row image, the one-cycle pop shadow)
    // ======================================================================
    mc_head_rec_t [NPAIR-1:0] w_rec1, w_rec2, w_rech, w_cand;
    logic         [NPAIR-1:0] w_hit;

    // One-hot: the pair whose column fired last cycle. Its record still shows
    // the popped head this cycle (the contract's one-cycle latency, pinned by
    // the records' fub test), so the pair is served from its second record.
    // No slot compare: that was 8 x 16 compares on the record's slot field
    // sitting at the head of the fire cone.
    logic [NPAIR-1:0] r_shadow;
    // CAM_LOOKUP on a lagged store: the pair whose column fired last cycle
    // FROM a lookup lane (one-hot; constant 0 otherwise), and per pair "the
    // candidate is a lookup lane's"
    logic [NPAIR-1:0] r_shadow_lu;
    logic [NPAIR-1:0] w_cand_lu;
    localparam bit LU_ROW_HIT = CAM_LOOKUP[MC_LU_ROW_HIT];

    always_comb begin
        for (int b = 0; b < NUM_BANKS; b++) begin
            w_rec1[2*b]   = rd_head_i [b];
            w_rec2[2*b]   = rd_head2_i[b];
            w_rec1[2*b+1] = wr_head_i [b];
            w_rec2[2*b+1] = wr_head2_i[b];
            w_rech[2*b]   = rd_lu_i[MC_LU_ROW_HIT][b];
            w_rech[2*b+1] = wr_lu_i[MC_LU_ROW_HIT][b];
        end
        for (int p = 0; p < NPAIR; p++) begin
            w_cand[p]    = r_shadow[p] ? w_rec2[p] : w_rec1[p];
            w_cand_lu[p] = 1'b0;
            // MC_LU_ROW_HIT: the younger row hit when the head is no hit
            // (r_shadow is constant 0 on an EXACT_REC build)
            // REC_LOCK (MC-043 review finding 2): a same-id-gated hit head
            // requests nothing (w_cok), so it must not hide the lane; the
            // record's gated hint lets the lane past it (w_cok stays the
            // authority: a stale hint costs at most one pick). Folds away
            // without REC_LOCK.
            if (LU_ROW_HIT && w_rech[p].vld && !r_shadow[p]
                && !(w_rec1[p].vld && ((w_rec1[p].hit && !(REC_LOCK && w_rec1[p].gated))
                                       || w_rec1[p].age_exceed))) begin
                w_cand[p]    = w_rech[p];
                w_cand_lu[p] = 1'b1;
            end
            // lagged store, the cycle after a lookup-lane column: the lane was
            // formed without the popped entry (mc_bank_head_records), so take
            // it again, else the head -- never head2 (the pop shadow's pick),
            // which can be the entry just fired (pumice TASK-063 tweak 1; it
            // was "no candidate", a column every other cycle)
            if (r_shadow_lu[p]) begin
                w_cand[p]    = w_rech[p].vld ? w_rech[p] : w_rec1[p];
                w_cand_lu[p] = w_rech[p].vld;
            end
            // The record's hit is classified at the storage edge against the
            // scheduler's REGISTERED row image, one cycle stale: a stale 1
            // after a PRE is blocked by the live safe_rdwr below (row_valid
            // is 0), a stale 0 after an ACT costs nothing while tRCD >= 2.
            w_hit [p] = w_cand[p].vld && w_cand[p].hit;
        end
    end

    // ---- REC_LOCK: each pair's candidate record's per-slot facts ------------
    // The CAM's flops at the candidate's slot (a record is registered with
    // its post-edge slot and the CAM's flops move at the same edge, so this is
    // the record's state now, exact). One slot lookup per pair, in parallel
    // with w_cand's other fields. w_cmore: the candidate has bursts after its
    // next one; w_cmore2: ... and after the one behind it; w_cok: a column
    // candidate (the read same-id gate open). Constant (0 / 0 / 1) without
    // REC_LOCK.
    // w_cgs: the decode's column permission, COLOK or the read CAM's
    // gate-soon hint (MC-043 fix round, round 11 cause 2): a same-id-gated
    // successor requests its column the cycle before its gate opens, so it
    // follows its predecessor's last burst at tCCD. Only the decode reads
    // it; the fire (w_class_ok) and the lock (w_lk_spec) keep w_cok.
    logic [NPAIR-1:0] w_cmore, w_cmore2, w_cok, w_cgs;
    // w_lane_held: the pair's candidate is the row-hit lane's, taken past a
    // gated HIT head (the review finding 2 bypass) -- so an older record of
    // the bank waits on this very row. Such a column never auto-precharges:
    // the lane record's behind_same_row counts only YOUNGER records, and an
    // AP closed the row under the older one, which re-opened it (pumice
    // test_pumice_top_perf seeds 27 / 35, MC-043 fix round). 0 without
    // REC_LOCK.
    logic [NPAIR-1:0] w_lane_held;
    always_comb
        for (int p = 0; p < NPAIR; p++)
            w_lane_held[p] = REC_LOCK && w_cand_lu[p] && w_rec1[p].vld && w_rec1[p].hit;
    generate if (REC_LOCK) begin : g_rec_x
        if (!EXACT_REC) begin : g_bad_rec_lock
            $error("mc_cmd_arb_bank: REC_LOCK needs EXACT_REC (the record store's exact records)");
        end
        // MC-043 timing round 1: from the candidate RECORD (its post-edge
        // gated / more / more2 / gsoon flops, mc_bank_head_records RECORD),
        // not by slot from the CAM: the 16-way slot lookup sat between the
        // record select and the fire's class check. Same values: the record
        // and the CAM's flops describe the same post-edge state.
        always_comb
            for (int p = 0; p < NPAIR; p++) begin
                w_cmore [p] = w_cand[p].more;
                w_cmore2[p] = w_cand[p].more2;
                w_cok   [p] = !w_cand[p].gated;
                w_cgs   [p] = !w_cand[p].gated || w_cand[p].gsoon;
            end
        wire _unused_slot_x = &{1'b0, rd_slot_x_i, wr_slot_x_i};
    end else if (GATED_ROW) begin : g_gated_row
        // the speculation reads the candidate record as the entry after the
        // winner; on a lagged store that record is still the entry just fired
        // and the column fired twice (MC-051 tag-bound store, 2026-12-24)
        if (!EXACT_REC) begin : g_bad_gated_row
            $error("mc_cmd_arb_bank: GATED_ROW needs EXACT_REC (a post-edge record store)");
        end
        assign w_cmore  = '0;
        assign w_cmore2 = '0;
        always_comb
            for (int p = 0; p < NPAIR; p++) begin
                w_cok[p] = !w_cand[p].gated;
                w_cgs[p] = !w_cand[p].gated || w_cand[p].gsoon;
            end
        wire _unused_rec_x = &{1'b0, rd_slot_x_i, wr_slot_x_i, rec_lock_brk_i};
    end else begin : g_no_rec_x
        assign w_cmore  = '0;
        assign w_cmore2 = '0;
        assign w_cok    = '1;
        assign w_cgs    = '1;
        wire _unused_rec_x = &{1'b0, rd_slot_x_i, wr_slot_x_i, rec_lock_brk_i};
    end endgenerate

    // ======================================================================
    // tRFC / tZQCS recovery counters and the refresh demand blocks
    // (lifted from mc_bank_sched; see that history in MC-003)
    // ======================================================================
    // Full CSR width (16): a narrower counter can only hold a long tRFC /
    // tZQCS by enforcing it short (memory-controllers ISSUE-010).
    logic [15:0] r_rfc_cnt, r_zqcs_cnt;
    // The round-robin pick of one request set as a one-hot: the age
    // tie-break, then the lowest bit at or above the rotor, else the lowest.
    //
    // MC-022: written as four lowest-set-bit isolations in parallel (aged and
    // at/above the rotor, aged, at/above the rotor, any) and a 4:1 select on
    // two any-flags. The same function as the serial form it replaced
    // (a = aged-filter(s); f = rotor-filter(a); f & (~f + 1)), which chained a
    // 16-wide OR, a mux, another 16-wide OR, a mux and the +1 carry chain on
    // the pick cone (CARRY4 x2 of the 13 levels on the sys100 worst path).
    // Each isolation here is "bit i set and no lower bit set": LUTs only.
    // The formal golden copy keeps the serial form; equiv / equiv_n4 / dual
    // prove the two identical.
    function automatic logic [NPAIR-1:0] lsb_onehot(input logic [NPAIR-1:0] v);
        logic [NPAIR-1:0] o;
        for (int i = 0; i < NPAIR; i++) begin
            o[i] = v[i];
            for (int j = 0; j < i; j++) o[i] = o[i] & ~v[j];
        end
        return o;
    endfunction
    // the age tie-break alone: the aged members of a set, if it has any
    function automatic logic [NPAIR-1:0] age_refine(input logic [NPAIR-1:0] s,
                                                    input logic [NPAIR-1:0] aged);
        return (|(s & aged)) ? (s & aged) : s;
    endfunction
    // a one-hot's index (an OR of the set bit's index; 0 for an empty vector)
    function automatic logic [PAIRW-1:0] oh_enc(input logic [NPAIR-1:0] oh);
        logic [PAIRW-1:0] e;
        e = '0;
        for (int i = 0; i < NPAIR; i++) if (oh[i]) e |= PAIRW'(i);
        return e;
    endfunction
    function automatic logic [NPAIR-1:0] rr_onehot(input logic [NPAIR-1:0] s,
                                                   input logic [NPAIR-1:0] aged,
                                                   input logic [NPAIR-1:0] below);
        logic [NPAIR-1:0] sa, sau, su;
        sa  = s & aged;
        sau = sa & ~below;
        su  = s & ~below;
        if (|sa) return (|sau) ? lsb_onehot(sau) : lsb_onehot(sa);
        else     return (|su)  ? lsb_onehot(su)  : lsb_onehot(s);
    endfunction
    // "busy" = count != 0, kept as a register beside each counter (r_*_nz,
    // loaded from the next value) so the full 16-bit width adds no zero-detect
    // to the refresh / demand-block cone: each reader sees one flop.
    logic        w_rfc_busy, w_zq_busy;
    logic        r_rfc_nz, r_zq_nz;
    assign w_rfc_busy = r_rfc_nz;
    assign w_zq_busy  = r_zq_nz;
    // tZQCS blocks every command, like tRFC (JESD79-3F 5.5; the FRFCFS core's
    // scoria BUG-002 fix, carried here for gabbro TASK-001, the first BANK_PICK
    // build with HAS_ZQ). Constant 0 without HAS_ZQ: the counter never loads.
    logic        w_rank_busy;
    assign w_rank_busy = w_rfc_busy || w_zq_busy;

    // Refresh-episode demand block: while a refresh is requested or draining,
    // no demand op to the affected bank(s) may fire (REFab = all banks,
    // REFpb = the target). A column launched into the refresh window returns
    // data the aligner mis-captures; an ACT squeezed in ahead of the deferred
    // REF leaves the RTL row image open on a bank the device closed
    // (MC-003 2026-10-15 / 10-17).
    logic [NUM_BANKS-1:0] w_ref_dmd_block;
    logic [1:0]           r_maint_gap;
    logic                 w_maint_quiet;
    // a requester that closes the open rows itself: maintenance (ISSUE-023)
    // and the DDR3 / DDR4 ZQ port (ISSUE-038)
    logic                 w_close_req;
    assign w_close_req = maint_req_i || (HAS_ZQ && zq_req_i);
    always_comb begin
        for (int b = 0; b < NUM_BANKS; b++)
            w_ref_dmd_block[b] = ((refresh_req_i || refresh_drain_i)
                                  && (!refresh_kind_i || (BKW'(b) == refresh_bank_i)))
                              || w_close_req || w_maint_quiet;
    end
    // Maintenance (memory-controllers ISSUE-023) claims the bus as a REFab
    // does: a request blocks demand to every bank and the override below
    // closes the open rows, so it never waits on a refresh or the page policy
    // to do it. After its grant the bus stays quiet for the hold; the two
    // cycles behind the grant cover the hold's registers (and tMRR after a
    // DQ-calibration MRR, which has no hold: REF is legal between its MRRs).
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) r_maint_gap <= 2'b00;
        else                        r_maint_gap <= {r_maint_gap[0], maint_req_i && maint_grant_o};
    )
    assign w_maint_quiet = maint_hold_i || (r_maint_gap != 2'b00);

    logic [15:0] w_rfc_ld;
    assign w_rfc_ld = (cmd_op_o == OP_REFPB && t_rfc_pb_i != 8'd0)
                    ? {8'h0, t_rfc_pb_i} : t_rfc_i;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_rfc_cnt <= '0;
            r_rfc_nz  <= 1'b0;
        end else if (refresh_grant_o) begin
            r_rfc_cnt <= w_rfc_ld;
            r_rfc_nz  <= (w_rfc_ld != '0);
        end else if (w_rfc_busy) begin
            r_rfc_cnt <= r_rfc_cnt - 1'b1;
            r_rfc_nz  <= (r_rfc_cnt != 16'd1);
        end
    )

    // tRFC window demand block: the granted refresh closes the bank(s) at the
    // DEVICE while the bank timers keep their row image (REF sends no
    // row-clear), so a demand column decoded against an "open" image would
    // fire into a refreshing bank (MC-003 2026-10-17 tREFI=100).
    logic r_rfc_ab;
    logic [BKW-1:0] r_rfc_bank;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_rfc_ab    <= 1'b1;
            r_rfc_bank  <= '0;
        end else if (refresh_grant_o) begin
            r_rfc_ab   <= (cmd_op_o == OP_REF);
            r_rfc_bank <= refresh_bank_i;
        end
    )
    logic [NUM_BANKS-1:0] w_rfc_dmd_block;
    always_comb begin
        for (int b = 0; b < NUM_BANKS; b++)
            w_rfc_dmd_block[b] = (w_rfc_busy
                                  && (r_rfc_ab || (BKW'(b) == r_rfc_bank)))
                              || w_zq_busy;
    end
    generate if (HAS_ZQ) begin : g_zq
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) begin
                r_zqcs_cnt <= '0;
                r_zq_nz    <= 1'b0;
            end else if (zq_grant_o) begin
                r_zqcs_cnt <= t_zqcs_i;
                r_zq_nz    <= (t_zqcs_i != '0);
            end else if (w_zq_busy) begin
                r_zqcs_cnt <= r_zqcs_cnt - 1'b1;
                r_zq_nz    <= (r_zqcs_cnt != 16'd1);
            end
        )
    end else begin : g_no_zq
        // No ZQ: both are constant 0, so tie them off. A reset-only
        // ALWAYS_FF_RST (no else arm) does not elaborate in yosys-slang
        // (memory-controllers BUG-014).
        assign r_zqcs_cnt = '0;
        assign r_zq_nz    = 1'b0;
    end endgenerate

    // ======================================================================
    // Stage 1: per-pair decode -> registered request / class
    // ======================================================================
    logic [NPAIR-1:0] r_req, r_aged;
    logic [NPAIR-1:0][MC_HEAD_SLOT_W-1:0] r_rslot;   // REC_LOCK: the record slot each request was decoded for
    logic [NPAIR-1:0] r_oact;            // REC_LOCK: the oldest read record's ACT request (row tie-break)
    cls_e             r_cls [NPAIR];
    logic [NPAIR-1:0] r_is_col;          // r_cls == CL_COL, registered with it (MC-011: the compare was a level on every request bit)
    // REC_LOCK (MC-043 hop bubble): a pair that asked for an ACT last decode,
    // still on the same record, whose bank's (registered) row image has just
    // gone active: the ACT that opened it was for this record (or for the
    // other direction, which the fire stage's live hit check refuses). The
    // record's own hit bit lags the row image by one more edge; until it
    // shows, the decode treats the record as the hit it now is. Flops only
    logic [NUM_BANKS-1:0] r_bank_act_q;
    logic [NUM_BANKS-1:0] r_act_wr;     // the direction of the bank's last ACT (1 = write; the decode term below)
    logic [NPAIR-1:0]     w_hit_dec;
    // the direction register (loaded below with the winner); declared here
    // because DIR_OWNS_ROWS reads it in this decode
    logic             r_dir;            // 0 = reads, 1 = writes
    logic [7:0]       r_dir_batch;
    logic             r_dir_flip;       // r_dir turned last cycle (cap, drain or a fire of the other direction)
    logic             r_batch_done;     // r_dir_batch >= the cap, as a register (the compare on its next value)
    logic             w_own_blk;        // DIR_ADAPT: the owner is blocked (may close the other side's row); driven below

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_req    <= '0;
            r_aged   <= '0;
            r_oact   <= '0;
            r_is_col <= '0;
            for (int p = 0; p < NPAIR; p++) r_cls[p] <= CL_NONE;
        end else begin
            for (int p = 0; p < NPAIR; p++) begin
                automatic logic [BKW-1:0] pb = BKW'(p >> 1);   // the pair's bank
                automatic logic req    = 1'b0;
                automatic cls_e cls    = CL_NONE;
                automatic logic blocked = w_ref_dmd_block[pb] || w_rfc_dmd_block[pb];
                if (w_cand[p].vld && !blocked) begin
                    if (w_hit_dec[p]) begin
                        // row hit: column when tRCD is within the pipe depth.
                        // Sink room (drain FIFO / return ring) is the
                        // ARBITER's check, one cycle before the fire, not
                        // this stage's: gating here too, two cycles ahead of
                        // the rate-matched commit predicate, halved the
                        // single-beat write stream (board geometry, 1 commit
                        // per 2 cycles).
                        // REC_LOCK: a same-id-gated read record is no column
                        // candidate (and, a hit, wants no row command either)
                        // until its gate opens -- or opens soon (w_cgs: the
                        // fire re-checks the gate itself)
                        if (bank_rdwr_ready_la_i[RK0][pb] && w_cgs[p]) begin
                            req = 1'b1; cls = CL_COL;
                        end
                    end else if (bank_row_active_i[RK0][pb]) begin
                        // miss on an open row: close it, unless the other
                        // direction is still streaming hits on that row
                        // (aging lifts the courtesy: no starvation)
                        if (bank_pre_ready_la_i[RK0][pb]
                            && (!w_hit[p ^ 1] || (PRE_COURTESY_AGED && w_cand[p].age_exceed)
                                || (k_dir_owns_rows && (p[0] == r_dir) && !r_batch_done)
                                || (w_own_blk && (p[0] == r_dir)))) begin
                            req = 1'b1; cls = CL_PRE;
                        end else if (bank_act_ready_la_i[RK0][pb]
                                     && !w_rank_busy && !maint_busy_i) begin
                            // an AUTO-PRECHARGING row: it still reads open
                            // and takes no PRE, but the timer's LA_AP term
                            // already says its self-close + tRP lands within
                            // the pipe depth (act_la is otherwise false on an
                            // open row). Request the ACT now; the fire stage
                            // re-checks the live row image and safe_act.
                            // Waiting for the row image to clear cost one
                            // cycle per AP row switch against an explicit
                            // PRE (granite TASK-003, 2026-10-30: col -> ACT
                            // 5 vs 4 after a read, 7 vs 6 after a write).
                            req = 1'b1; cls = CL_ACT;
                        end
                    end else begin
                        // closed bank: activate. The tRFC / maintenance
                        // blocks the fire stage drops on are checked here
                        // too, so a blocked ACT is not re-requested every
                        // cycle and dropped every cycle.
                        if (bank_act_ready_la_i[RK0][pb] && !w_rank_busy && !maint_busy_i) begin
                            req = 1'b1; cls = CL_ACT;
                        end
                    end
                end
                r_req   [p] <= req;
                r_cls   [p] <= cls;
                r_is_col[p] <= (cls == CL_COL);
                r_aged  [p] <= req && w_cand[p].age_exceed;
                // REC_LOCK: the oldest live read record's ACT leads the row
                // tie-break (first-come among equals; MC-043 REF recovery:
                // after a REF every bank's ACT asks at once and the rotor
                // handed the ACTs to younger, same-id-gated records first --
                // 327 of them ahead of the chain head on defaults
                // col_major_interleaved_bl16). Row set and lane pick only:
                // the class order, the column sets and the record lock's
                // aged break are untouched.
                r_oact  [p] <= REC_LOCK && !p[0] && req && (cls == CL_ACT)
                               && rd_slot_x_i[PTRW'(w_cand[p].slot)][MC_HX_OLDEST];
            end
        end
    )

    // REC_LOCK: the record slot each pair's request was decoded for. Data
    // only -- every read is qualified by r_req / r_is_col (both reset 0), so
    // it takes no reset (memory-controllers BUG-011: loaded in the reset
    // block's else arm with no reset value, it was a set/reset-same-priority
    // register, Synth 8-7137, the class of converters BUG-017).
    always_ff @(posedge aclk) begin
        for (int p = 0; p < NPAIR; p++) r_rslot[p] <= w_cand[p].slot;
    end

    // ======================================================================
    // Stage 2: arbiter -> registered winner {vld, pair, class}
    // ======================================================================
    // The EFFECTIVE winner the fire stage serves, as ONE register set: the
    // held winner while it waits on a timer, else the fresh pick (or the
    // short-hop speculation). Until 2026-11-08 this was three register sets
    // -- the arbiter's pick (loaded every cycle), last cycle's effective
    // winner and a hold bit -- resolved by a 2:1 mux in front of the fire
    // stage, so that no fire-cone term sat on a register's load path. The
    // mux output fanned out to ~90 loads (the rotor search, the candidate
    // mux, the bank of the live timer read) and on the granite 100 MHz
    // board build it was the root of every arbiter-cone failing path: one
    // LUT and two long nets before the search even started. The resolve
    // is done at the load instead (memory-controllers MC-011): the hold
    // decision (w_hold_next, the fire cone) selects between the current
    // winner, the speculation and the fresh pick at the D input, and the
    // fire stage reads flops. Cycle-exact with the mux form -- the register
    // holds what the mux produced -- proved against the golden copy in
    // formal/mc_common/mc_cmd_arb_bank.
    logic             r_win_vld;
    logic [PAIRW-1:0] r_win_pair;
    cls_e             r_win_cls;
    logic             w_win_vld;
    logic [PAIRW-1:0] w_win_pair;
    cls_e             w_win_cls;
    assign w_win_vld  = r_win_vld;
    assign w_win_pair = r_win_pair;
    assign w_win_cls  = r_win_cls;
    logic [PAIRW-1:0] r_rotor;

    // next-op hint from the fire stage (one-cycle pulse)
    logic             r_hint_vld;
    logic             r_hint_weak;   // REC_LOCK: a column hint for a same-id-gated record
    logic [PAIRW-1:0] r_hint_pair;
    cls_e             r_hint_cls;

    // ---- DUAL_ISSUE row lane: the second winner register and its pick ----
    // r2_*: the lane's held row command {vld, pair, class}. w2_*: this
    // cycle's pick (registers only, like the main pick) and this cycle's
    // fire (the live gate, beside the main fire). Driven in the lane block
    // below; every term reads 0 without the lane.
    // The lane itself is mc_row_lane (memory-controllers MC-028): r2_* are
    // its register, read back; w2_* its pick and fire.
    logic             w_dual;
    logic [PAIRW-1:0] r2_pair;
    logic [NPAIR-1:0] w2_pick_onehot;
    logic             w2_ride;                 // a rideable row request exists: the main select keeps columns
    logic             w2_col_cur, w2_col_oth;  // a column request is pending somewhere (ready or not): of the held direction / of the other
    logic             w2_any_col_ok;           // ... and the direction gate lets one of them fire (MC-017)
    logic             w2_load;
    logic             w2_fire, w2_hold, w2_act_fire, w2_pre_fire;
    logic [NPAIR-1:0] w2_stale_nxt;            // the lane's share of next cycle's stale mask
    logic             w2_hint_vld;
    cls_e             w2_hint_cls;
    assign w_dual = DUAL_ISSUE && dual_issue_en_i;

    // Short-hop speculation (register-only): when the held winner is a column
    // whose candidate is the last of its row and the following PRE's timer is
    // shorter than the pipe (tRTP / tWR < LA), the NEXT winner is that PRE,
    // assumed on the column firing now. If the column did not fire, the PRE
    // fails its class check next cycle (the row still holds the hit) and
    // costs nothing. Likewise ACT -> COL and PRE -> ACT for tRCD / tRP < LA.
    // This replaces a bypass that loaded the winner register straight from
    // the fire decision, i.e. put the whole fire cone on r_win's load path.
    logic         w_spec_vld;
    cls_e         w_spec_cls;
    logic [PAIRW-1:0] w_spec_pair;   // the speculated winner's pair: the winner's own, or (GATED_ROW) its successor
    logic             w_spec_x;      // the speculation is the cross-bank hop (GATED_ROW); taken only on the winner's fire
    logic             w_spec_take;   // the speculation the registers act on
    // GATED_ROW: per pair, a gate-soon ROW-HIT record (an in-order store's
    // entry right behind its direction's head), the bank-switch successor
    logic [NPAIR-1:0] w_succ_vec;
    logic         w_win_bsr, w_win_bempty;   // the winner's CANDIDATE flags (record, or 2nd record under the pop shadow)
    logic         w_win_hit;                 // the candidate's recorded hit (storage-edge register, one cycle stale)
    logic         w_win_ap_policy;
    logic         w_other_req;               // some pair other than the winner is requesting

    logic [NPAIR-1:0] w_req_ok, w_req_col, w_req_col_dir, w_req_row, w_req_aged;
    logic [NPAIR-1:0] w_req_aged_row;    // the row sets' tie-break: aged, or the oldest read record's ACT
    logic [NPAIR-1:0] w_req_aged_lane;   // the row lane's tie-break (LANE_AGED)
    logic [NPAIR-1:0] w_sel, w_below_mask, w_hint_vec;
    logic             w_sel_is_hint;
    logic [NPAIR-1:0] w_pick_onehot;
    // which source the class select took, resolved in parallel with the
    // per-source one-hots (see the pick below)
    typedef enum logic [2:0] {SRC_NONE, SRC_HINT, SRC_CDIR, SRC_COL, SRC_ROW} src_e;
    src_e             w_sel_src;
    logic [NPAIR-1:0] w_oh_cdir, w_oh_col, w_oh_row;
    logic             w_rd_col_any, w_wr_col_any;
    logic             w_rd_col_pend, w_wr_col_pend;   // columns coming in a direction (pre stale mask)
    logic             w_cur_queued;                   // the current direction has a queued head (DIR_HOLD_IDLE)
    logic             w_rd_row_any, w_wr_row_any;     // a row request (ACT / PRE) of that direction is live (MC-017)
    logic             w_dir_hold_idle;                // ... and it has fired within DIR_HOLD_IDLE cycles: the register holds (MC-017)
    logic [7:0]       r_dir_idle;                     // cycles since the current direction last fired
    logic             r_rd_col_more, r_wr_col_more;   // last cycle's column fire left a same-row entry behind it
    logic             w_xdir_ok;                      // the other direction's columns may be taken
    logic [NPAIR-1:0] w_req_row_pref;                 // row commands, the preferred direction first
    logic [NPAIR-1:0] w_row_pref_mask;                // pairs of the preferred direction (registers only)
    logic             w_row_pref_any;                 // the preferred direction has a row request (registers only)
    logic             w_oth_req_any;                  // the other direction has any request (registered)
    logic             w_hint_ok, w_hint_is_col;
    logic             w_pick_vld;
    logic [PAIRW-1:0] w_pick_pair;
    cls_e             w_pick_cls;
    logic [1:0]       w_row_cls_v;      // the row set's class through its one-hot

    // Fire-stage facts the arbiter needs (declared here, driven in stage 3):
    // the held winner's candidate record and the class alternation bit.
    mc_head_rec_t     w_sel_cand;
    logic             r_last_was_row;     // last demand fire was ACT/PRE -> prefer columns now
    logic [PAIRW-1:0] w_rotor_eff;

    // Sink room is checked HERE, one cycle before the fire, and not at the
    // fire stage: the write CAM's commit_ready answers "will a commit decided
    // now be accepted next cycle" and is itself a function of this cycle's
    // commit_valid (mc_rec_wr_cam, rate-matched commit), so gating the fire
    // on it is a combinational loop. A column that passed this check fires
    // unconditionally and the CAM accepts it by construction (only pops can
    // happen in between). The FRFCFS core makes the same split at its
    // pre-pick.
    //
    // The search starts past the EFFECTIVE winner's pair, and the rotor
    // follows a fire: r_req lags a fire by a cycle (decode -> request ->
    // arbiter), so in the fire cycle the winner's own request is stale --
    // after a row command, or a column that empties its pair, re-picking it
    // costs a dropped cycle (a bank-rotating single-entry write stream ran
    // at 50%, twice). Starting past it serves every other requester first;
    // with no other requester the search wraps to the same pair, which is
    // the one-column-per-cycle path (a stale re-pick then drops at the fire
    // stage at no cost: the hint or the refreshed request lands in the same
    // cycle). Because the effective winner HOLDS while it waits on a timer,
    // the search start is stable while it waits: the next pick is the same
    // pair every cycle, and the fire order is the request order. (A rotor
    // that moved past the fresh pick every cycle walked on under tCCD and
    // fired whichever pair it had reached: bank 0's second read before banks
    // 1-3's first, +20 cycles on the return ring. A rotor that only moved on
    // a fire re-picked the fired pair in the fire cycle, before anything
    // registered could mask it.)
    // REC_LOCK: the RECORD LOCK (see the header). r_win_lock is a register
    // loaded WITH the winner, decided a cycle ahead (registered form,
    // mc_record_store.md section 9 timing item 1): "the held winner is a
    // column of a record that has a burst after it". The lock adds one 2:1
    // mux with a FLOP select at the root of this cone: the search starts at
    // the winner's pair instead of past it.
    logic             r_win_lock;
    logic             w_lk_spec;     // the held winner's record keeps its stream (driven below)
    assign w_rotor_eff = w_win_vld ? (((REC_LOCK && r_win_lock) ? w_win_pair
                                                                : (w_win_pair + PAIRW'(1))))
                                   : r_rotor;
    // the write sink's room, registers only (see the port note)
    logic w_wr_sink_ok;
    assign w_wr_sink_ok = wr_commit_ready_now_i;
    // The effective winner's OWN request is stale whenever it cannot be the
    // pair's next command: a row command (the pair wants a column or an ACT
    // next, which the hint / speculation carry), or a column with NO
    // SAME-ROW entry behind it (the next entry is a miss, or there is none:
    // a PRE or an ACT comes next, never this request again). The request
    // register describes a fired entry for TWO cycles -- the fire cycle (it
    // was decoded from the record the cycle before the pick) and the cycle
    // after (decoded from the record in the fire cycle, which still shows
    // the entry; the pop shadow re-aims the CANDIDATE that cycle, not the
    // request) -- so the pair is masked out of the pick for both:
    //
    //   cycle N   (fire): the pick / held / speculated source, from NEXT
    //             cycle's effective winner, which this cycle already
    //             knows (hold, speculation or the fresh pick). Keyed on the
    //             CANDIDATE's flag, read live through the pop shadow (w_cand
    //             / w_sel_cand), never the decode's one-cycle-old copy,
    //             which at a burst end still describes the previous entry.
    //             Without it the class alternation (after a column, prefer
    //             row commands) re-picked the pair whose ACT was firing that
    //             very cycle, and every row switch under interleaved traffic
    //             paid a bubble (col_ilv 418 vs 459 MB/s).
    //   cycle N+1: the fire term, from the FIRE, keyed on the fired record's
    //             behind_empty. Without it a column that emptied its pair
    //             was re-picked the cycle after it fired (the arbiter saw
    //             its request, the fire stage saw an empty candidate),
    //             failed its class, and that free slot went to the page
    //             policy's idle-timeout close (tr_init 2 on this board),
    //             which closed another generator's open row: one ACT per
    //             eight columns with eight generators, 461 vs Phase 2's 567
    //             MB/s. Phase 2's trace shows the same timeout request
    //             asserted in 1 926 of 2 063 cycles and never served,
    //             because its slot-compared shadow left no free slot; all
    //             187 closes in the Phase 3 trace sit exactly two cycles
    //             after a column fire of the stale winner's pair. An empty
    //             pair has nothing legitimate to pick, so this cycle costs
    //             nothing; a mask keyed on "another row behind" instead
    //             cost the write PRE a cycle (col_major writes 291 vs 311),
    //             since the hint / speculation carry that case.
    //
    // A streaming column (same row behind) is never masked: the search past
    // the winner wraps to it when it is alone, the one-column-per-cycle
    // path. The mask is ONE REGISTER, resolved at its load like the winner
    // above: the cycle-N sources (the fresh pick as the one-hot the arbiter
    // already isolates, never the encoded index; the held and the
    // speculated winner from registers) are selected by the hold decision
    // and the speculation bit at the D input, ORed with the N+1 term, so
    // the arbiter's request set starts from a flop. Until 2026-11-08 the
    // three sources were registered separately and resolved next cycle by
    // the registered hold and speculation bits -- two LUT levels at the
    // root of the arbiter cone, on every pair (MC-011).
    logic [NPAIR-1:0] r_self_stale;
    logic [NPAIR-1:0] w_self_stale;
    assign w_self_stale = r_self_stale;
    logic [NPAIR-1:0] w_stale_if;               // per pair: its request would be stale after a fire
    // Direction batch exhausted: the CSR cap (0 = no cap) reached, the row
    // gate below releases and the direction register's own cap logic flips.
    // A register: the same compare done on the counter's NEXT value one cycle
    // early (r_batch_done), so the select loop sees a flop. Live, the compare
    // sat in the stale -> select -> stale loop once the cap stopped being 0
    // (constant-folded away until 2026-10-30): -0.53 ns at 100 MHz.
    logic             w_dir_batch_done;
    assign w_dir_batch_done = r_batch_done;
    // Row yield: the holder's row commands stop going first. At the batch
    // cap, and under DIR_ADAPT when the waiting direction is starved
    // (r_starved, a register). The starvation turn needs a column on the
    // waiting side; a side whose bank holds the other direction's row has
    // only a PRE / ACT, and with the holder's row commands preferred and its
    // short-hop hint chaining rows those never won: one writer and two
    // readers on one bank held the writes 3,318-25,620 cycles at every
    // SCHED_DIR_STARVE (memory-controllers BUG-020, 2026-12-17). Yielding
    // lets the starved side's ACT open its row, its first column fires and
    // the cross-direction fire turns the bus.
    // Only a ROW-ONLY starved side yields: with any column request of its
    // own (registered requests, off the select loop) the starvation turn
    // already serves it, and yielding the holder's rows there let the
    // waiting side's PREs close rows the holder was still streaming
    // (granite windows mixed_bl8: 837.7 -> 684.7 MB/s with the
    // unconditional yield, reads 568 -> 425).
    logic             w_adapt_starved;
    logic             w_oth_col_req;
    logic             w_row_yield;
    always_comb begin
        w_oth_col_req = 1'b0;
        for (int p = 0; p < NPAIR; p++)
            if (r_req[p] && r_is_col[p] && (p[0] != r_dir)) w_oth_col_req = 1'b1;
    end
    assign w_row_yield = w_dir_batch_done || (w_adapt_starved && !w_oth_col_req);

    // ---- DIR_ADAPT: the adaptive switch permission (see the parameter) -----
    // w_adapt_on: the policy is live this cycle; w_adapt_go: the other
    // direction may take the bus. Flops and registered compares only.
    logic w_adapt_on, w_adapt_go;
    // direction next state (the register block above loads these)
    logic       w_dir_nxt, w_dir_flip_nxt;
    logic [7:0] w_dir_batch_nxt;
    always_comb begin
        for (int p = 0; p < NPAIR; p++) w_stale_if[p] = !r_is_col[p] || !w_cand[p].behind_same_row;
    end
    always_comb begin
        for (int p = 0; p < NPAIR; p++) begin
            automatic logic sink_ok = !r_is_col[p]
                                   || (p[0] ? w_wr_sink_ok : rd_issue_ready_i);
            w_req_ok     [p] = r_req[p] && sink_ok && !w_self_stale[p];
            // REC_LOCK (MC-043 multi-id failed picks): a column request is the
            // decode's, for the record the pair held two cycles ago; it stands
            // only while the pair's CURRENT candidate may take a column (gate
            // open, or opening soon: w_cgs). After a record switch onto a
            // still-gated record the leftover request won the select and failed
            // COLOK at the fire with an open column waiting
            // (bank_interleave col_major_interleaved_bl8_multiid: 919 of 1,209
            // failed picks). The fire still re-checks COLOK.
            // ... and (MC-043 multi-id) after a record switch since the
            // decode (the request is the previous record's), only a gate that
            // is already open: a gate-soon hint is about a predecessor whose
            // last burst may lose its slot to another id
            w_req_col    [p] = w_req_ok[p] && r_is_col[p]
                            && (!REC_LOCK || (r_rslot[p] != w_cand[p].slot ? w_cok[p] : w_cgs[p]))
                            // GATED_ROW: a gate-soon column was decoded ahead; it
                            // enters the select only once the record is the head
                            && (!GATED_ROW || w_cok[p]);
            w_req_col_dir[p] = w_req_col[p] && (p[0] == r_dir);
            w_req_row    [p] = w_req_ok[p] && !r_is_col[p];
            w_req_aged   [p] = w_req_ok[p] && r_aged[p];
            w_req_aged_row[p] = w_req_ok[p] && (r_aged[p] || r_oact[p]);
            w_req_aged_lane[p] = w_req_ok[p] && ((LANE_AGED && r_aged[p]) || r_oact[p]);
        end
        w_rd_row_any = 1'b0; w_wr_row_any = 1'b0;
        for (int b = 0; b < NUM_BANKS; b++) begin
            if (w_req_row[2*b])   w_rd_row_any = 1'b1;
            if (w_req_row[2*b+1]) w_wr_row_any = 1'b1;
        end
        w_oth_req_any = 1'b0;
        for (int b = 0; b < NUM_BANKS; b++)
            if (r_req[2*b + (r_dir ? 0 : 1)]) w_oth_req_any = 1'b1;
        w_rd_col_any = 1'b0; w_wr_col_any = 1'b0;
        w_rd_col_pend = 1'b0; w_wr_col_pend = 1'b0;
        for (int b = 0; b < NUM_BANKS; b++) begin
            if (w_req_col[2*b])   w_rd_col_any = 1'b1;
            if (w_req_col[2*b+1]) w_wr_col_any = 1'b1;
            // pending = a registered column request with its sink open, the
            // stale masks NOT applied: the direction still has columns coming
            // even while the pair that just fired is masked for two cycles
            if (r_req[2*b]   && r_is_col[2*b]   && rd_issue_ready_i) w_rd_col_pend = 1'b1;
            if (r_req[2*b+1] && r_is_col[2*b+1] && w_wr_sink_ok)     w_wr_col_pend = 1'b1;
        end
        // The cycle after a column fire the fired pair's request register is
        // EMPTY (decode lags the fire by one cycle; trace 2026-10-26, cycle
        // 63343: req 0010, the read pair alone), so r_req cannot say "more
        // columns coming" at the one cycle it matters. The fire stage knew:
        // the candidate's behind_same_row at the fire is a column behind it.
        // DIR_HOLD_IDLE: a queued head of the current direction, off the
        // registered records (no pop-shadow mux)
        w_cur_queued = 1'b0;
        for (int b = 0; b < NUM_BANKS; b++)
            if (r_dir ? wr_head_i[b].vld : rd_head_i[b].vld) w_cur_queued = 1'b1;
        if (r_rd_col_more) w_rd_col_pend = 1'b1;
        if (r_wr_col_more) w_wr_col_pend = 1'b1;
        // Direction stickiness (sim trace 2026-10-26, conc_banks): the
        // fall-through to the OTHER direction's columns ran every time the
        // current direction's only column was stale-masked (two cycles after
        // each fire); the other column was then picked and HELD through its
        // turnaround timer while the first direction's next column came back
        // and waited its turn -- one flip per column, tWTR+1 one way and the
        // PHY-floor tRTW (~21) the other: 216 cycles per 8-column burst,
        // 21.5 MB/s a side on the board and in the proxy. Hold the direction
        // while it has pending columns, until the batch cap (255 on granite,
        // GRANITE_DIR_BATCH_MAX, read back in a read-only CSR) lets the
        // other direction in.
        w_dir_hold_idle = RUNTIME_POLICY_KNOBS
                        ? ((knobs_i.dir_hold_idle != 8'd0) && w_cur_queued
                           && (r_dir_idle < knobs_i.dir_hold_idle))
                        : ((DIR_HOLD_IDLE > 0) && w_cur_queued && (r_dir_idle < 8'(DIR_HOLD_IDLE)));
        w_xdir_ok = w_adapt_on ? w_adapt_go
                  : (!((r_dir ? w_wr_col_pend : w_rd_col_pend) || w_dir_hold_idle)
                     || w_dir_batch_done);
        // The lane's "a column is pending somewhere" counts only columns the
        // direction register lets fire: the held direction's own, or the
        // other direction's when w_xdir_ok. The other direction's gated
        // columns kept it 1 while the new direction's first row command sat
        // in the lane, masked from the main select and with no column to
        // ride beside -- nine idle cycles, then the drain flip handed the bus
        // back (mixed window, lane on: 127 of 128 read turns with zero
        // columns; memory-controllers MC-017, 2026-11-15).
        w2_any_col_ok = w2_col_cur || (w2_col_oth && w_xdir_ok);
        // Row commands follow the direction too, until the batch cap. With
        // an auto-precharge close the bank empties by itself and BOTH
        // directions' heads ask for its ACT in the same cycle; the rotor had
        // just moved past the pair that fired, so the ACT went to the other
        // direction and the bus turned around on every row (granite TASK-003,
        // 2026-10-30, concurrent col_major on one bank: R row, W row, R row
        // ... with tRTW at every switch -- 109 MB/s a side under the drain AP
        // and the hybrid against fixed_open's 166 / 345, whose explicit PRE
        // keeps the row switch inside one pair via the short-hop speculation).
        // At the cap the preference turns round: the other direction's row
        // commands go first, so its ACT opens the row its columns need and
        // its first column fire flips r_dir (a row-only direction has no
        // column for the register's own cap flip to see).
        // The "does the preferred direction have one" test reads the
        // REGISTERED requests, not the stale-masked live set: off the
        // stale -> select -> stale loop, where the live form cost -0.58 ns at
        // 100 MHz. A preferred request that is stale-masked this cycle
        // leaves the class empty for that cycle (no other-direction
        // fall-through), one bubble at most.
        for (int p = 0; p < NPAIR; p++)
            w_row_pref_mask[p] = (p[0] == r_dir) != w_row_yield;
        w_row_pref_any = 1'b0;
        for (int p = 0; p < NPAIR; p++)
            if (r_req[p] && !r_is_col[p] && w_row_pref_mask[p]) w_row_pref_any = 1'b1;
        // (MC-017 tried gating this fall-through while the register is held,
        // so the other direction's ACT could not re-open a bank the holder
        // was about to close: fair, but the lane-off mixed window fell 524 ->
        // 321 MB/s -- the other direction's row commands under the holder's
        // columns ARE the lane-off form of the row lane. Left as it was.)
        w_req_row_pref = w_row_pref_any ? (w_req_row & w_row_pref_mask) : w_req_row;

        // the hint is a request of its own class (a column hint whose sink
        // has no room is dropped; the decode re-presents it)
        w_hint_is_col = (r_hint_cls == CL_COL);
        w_hint_ok     = r_hint_vld && (!w_hint_is_col
                                       || (r_hint_pair[0] ? w_wr_sink_ok : rd_issue_ready_i))
                        // REC_LOCK: a gated record's column hint does not
                        // outrank another pair's column request
                        && !(w_hint_is_col && r_hint_weak
                             && |(w_req_col_dir & ~(NPAIR'(1) << r_hint_pair)))
                        // the short-hop hint (PRE -> ACT -> COL on one pair)
                        // yields at the batch cap, or the other direction's
                        // starvation (w_row_yield), when the other direction
                        // is waiting; it would otherwise chain one
                        // direction's rows past the cap indefinitely
                        && !(w_row_yield && (r_hint_pair[0] == r_dir) && w_oth_req_any)
                        // and a COLUMN hint of the direction that does not
                        // hold the register obeys the direction gate the
                        // plain column set obeys (memory-controllers MC-017,
                        // 2026-11-15): on the mixed window every cap flip
                        // handed the reads the register and the writes took
                        // it back within five cycles through this path --
                        // the owner's PRE had closed the read's row in the
                        // flip cycle, its ACT on the same bank won the row
                        // fall-through while the read's own ACT request was
                        // a cycle behind, and the ACT's hinted column fired
                        // ungated: 136 of 143 read turns ended with zero
                        // columns, the reads ran after the writes (sim pool
                        // 8: 476 / 300, union 601). Row hints are not gated:
                        // the row preference mask already orders them.
                        && (!w_hint_is_col || (r_hint_pair[0] == r_dir) || w_xdir_ok);
        w_hint_vec    = NPAIR'(1) << r_hint_pair;

        // Request set. The two classes ALTERNATE: after a row command prefer
        // columns, after a column prefer row commands -- with both classes
        // pending this interleaves one bank's ACT with another's column (A0
        // A1 C0 A2 C1 ...: the ACT stream runs at tRRD and the columns fill
        // the gaps), where a fixed priority either starves the columns
        // behind a run of ACTs or holds every ACT behind the column stream.
        // With one class pending the other falls through, so a single-bank
        // stream is untouched. Within a class the hint leads, then the
        // current direction's columns, then any.
        // The stale mask's one-hot is computed per request set, in parallel
        // with the class select, and the select's source picks one of them:
        // the carry chain no longer follows the select on the stale ->
        // select -> stale loop (granite TASK-003, 2026-11-01: the chain sat
        // at the end of the 14-level worst path, -0.06 to -0.40 ns at 100 MHz
        // on seven builds). Cycle-exact with the serial form: each set gets
        // the same age tie-break and rotor search the selected set gets
        // below. A hint is a single pair, so its one-hot is itself.
        for (int p = 0; p < NPAIR; p++) w_below_mask[p] = (PAIRW'(p) < w_rotor_eff);
        w_oh_cdir = rr_onehot(w_req_col_dir,  w_req_aged, w_below_mask);
        w_oh_col  = rr_onehot(w_req_col,      w_req_aged, w_below_mask);
        w_oh_row  = rr_onehot(w_req_row_pref, w_req_aged_row, w_below_mask);
        // DUAL_ISSUE: a row request that can ride the lane does not take the
        // column's slot -- the select behaves as it does after a row command
        // (columns first). One that cannot ride still takes the slot below.
        if (r_last_was_row || w2_ride) begin
            if (w_hint_ok && w_hint_is_col)    begin w_sel = w_hint_vec;     w_sel_src = SRC_HINT; end
            else if (|w_req_col_dir)           begin w_sel = w_req_col_dir;  w_sel_src = SRC_CDIR; end
            else if (|w_req_col && w_xdir_ok)  begin w_sel = w_req_col;      w_sel_src = SRC_COL;  end
            else if (w_hint_ok)                begin w_sel = w_hint_vec;     w_sel_src = SRC_HINT; end
            else                               begin w_sel = w_req_row_pref; w_sel_src = SRC_ROW;  end
        end else begin
            if (w_hint_ok && !w_hint_is_col)   begin w_sel = w_hint_vec;     w_sel_src = SRC_HINT; end
            else if (|w_req_row)               begin w_sel = w_req_row_pref; w_sel_src = SRC_ROW;  end
            else if (w_hint_ok)                begin w_sel = w_hint_vec;     w_sel_src = SRC_HINT; end
            else if (|w_req_col_dir)           begin w_sel = w_req_col_dir;  w_sel_src = SRC_CDIR; end
            else if (w_xdir_ok)                begin w_sel = w_req_col;      w_sel_src = SRC_COL;  end
            else                               begin w_sel = '0;             w_sel_src = SRC_NONE; end
        end

        // Age as the WITHIN-CLASS tie-break (granite TASK-003 item 5, owner's
        // placement): among the pairs the choice above left in the set, an
        // aged one (the store's oldest-in-pool flag, age_exceed under a
        // nonzero age_thresh) goes ahead of the rotor. The choice itself --
        // direction, alternation, hint -- is not overridden: measured at the
        // TOP of the select (the previous form, 2026-10-25) the oldest head
        // outranked the direction register and the bus turned around on
        // nearly every pick with both directions live (stream reads -10
        // percent at 8 threads, the mixed family halved). A hint is a single
        // pair, so this either keeps it or leaves it alone. With the ages
        // compiled out (HAS_AGE 0) r_aged is all-zero and this is a no-op.
        //
        // round-robin: lowest index at or above the (effective) rotor, else
        // lowest overall -- after the age tie-break above, which is exactly
        // what rr_onehot gives each request set, so the winner's INDEX is the
        // encode of the selected source's one-hot (MC-022). Until 2026-11-25
        // it was re-derived serially from w_sel: the age refine, the rotor
        // filter and a 16-to-4 priority encode behind the class select, on
        // the r_is_col -> r_win_pair / r_win_cls paths of the sys100 build.
        // A hint is a single pair, so its index is r_hint_pair; an empty
        // select encodes 0, as the priority encode did.
        w_pick_vld  = |w_sel;
        case (w_sel_src)
            SRC_HINT: w_pick_pair = r_hint_pair;
            SRC_CDIR: w_pick_pair = oh_enc(w_oh_cdir);
            SRC_COL:  w_pick_pair = oh_enc(w_oh_col);
            SRC_ROW:  w_pick_pair = oh_enc(w_oh_row);
            default:  w_pick_pair = '0;
        endcase
        // the same pick as a one-hot, for the stale mask (per-source, above)
        case (w_sel_src)
            SRC_HINT: w_pick_onehot = w_hint_vec;
            SRC_CDIR: w_pick_onehot = w_oh_cdir;
            SRC_COL:  w_pick_onehot = w_oh_col;
            SRC_ROW:  w_pick_onehot = w_oh_row;
            default:  w_pick_onehot = '0;
        endcase
        // The pick's class, per SOURCE (memory-controllers MC-011, 2026-11-08):
        // a column set carries CL_COL by construction, the row set's class
        // (ACT or PRE) is read through its one-hot as an AND-OR, the hint's
        // is the hint's, and an empty pick reads pair 0's class as the index
        // encode did. The same value as r_cls[w_pick_pair] -- which was a
        // 16:1 mux behind the 16-to-4 priority encode, the last three levels
        // of the arbiter cone into the winner register on the granite 100 MHz
        // board build -- without the encode in front of it. A set that is
        // exactly the hinted pair takes the hint's class (see the hint note);
        // an EMPTY set (a column or row fall-through with nothing in it, or
        // SRC_NONE) reads pair 0's class, as the index encode did: the
        // equivalence proof sees it on the candidate coordinates.
        w_row_cls_v = '0;
        for (int p = 0; p < NPAIR; p++) w_row_cls_v |= {2{w_oh_row[p]}} & 2'(r_cls[p]);
        case (w_sel_src)
            SRC_ROW:  w_pick_cls = cls_e'(w_row_cls_v);
            SRC_HINT: w_pick_cls = r_hint_cls;
            default:  w_pick_cls = CL_COL;
        endcase
        if (!w_pick_vld) w_pick_cls = r_cls[0];
        // "the age-refined set is exactly the hinted pair", per source and in
        // parallel with the select (MC-022: the 16-bit compare on the selected
        // set was the last carry chain on the r_is_col -> r_win_cls path). A
        // hint source is the hinted pair by definition; SRC_NONE is empty and
        // the hint vector never is.
        case (w_sel_src)
            SRC_HINT: w_sel_is_hint = 1'b1;
            SRC_CDIR: w_sel_is_hint = (age_refine(w_req_col_dir,  w_req_aged) == w_hint_vec);
            SRC_COL:  w_sel_is_hint = (age_refine(w_req_col,      w_req_aged) == w_hint_vec);
            SRC_ROW:  w_sel_is_hint = (age_refine(w_req_row_pref, w_req_aged_row) == w_hint_vec);
            default:  w_sel_is_hint = 1'b0;
        endcase
        if (w_hint_ok && w_sel_is_hint) w_pick_cls = r_hint_cls;

        // ---- short-hop speculation on the held winner (registers only) ----
        // the candidate's flags, not the head record's: in a one-column-per-
        // cycle stream every column after the first fires from the 2nd record
        // (pop shadow), and the head's behind_same_row is 1 by definition --
        // reading it here killed the speculation exactly where it matters
        w_win_bsr       = w_sel_cand.behind_same_row;
        w_win_bempty    = w_sel_cand.behind_empty;
        w_win_hit       = w_sel_cand.hit;
        w_other_req     = |(w_req_ok & ~(NPAIR'(1) << w_win_pair));
        w_win_ap_policy = !w_cmore[w_win_pair] && !w_lane_held[w_win_pair] && (ap_mode_en_i ? ((ap_close_i[BKW'(w_win_pair >> 1)]
                                           && !(k_ap_sibling_hold && (w_win_bsr || w_hit[w_win_pair ^ 1])))
                                          || (k_ap_drain_armed && k_close_on_drain
                                              && drain_close_ok_i[BKW'(w_win_pair >> 1)]
                                              && !(REC_LOCK && drain_hold_i[BKW'(w_win_pair >> 1)])
                                              && !w_win_bsr && !w_hit[w_win_pair ^ 1]))
                        : (((page_policy_i == PAGE_POLICY_CLOSE)
                            && !(k_ap_sibling_hold && (w_win_bsr || w_hit[w_win_pair ^ 1])))
                           || (k_close_on_drain && !w_win_bsr
                               && !(REC_LOCK && drain_hold_i[BKW'(w_win_pair >> 1)])
                               && (!DRAIN_CLOSE_ARMED || drain_close_ok_i[BKW'(w_win_pair >> 1)])
                               && !(ap_conflict_only_i && w_win_bempty
                                    && !drain_close_ok_i[BKW'(w_win_pair >> 1)]))));
        // Only when the current winner CAN be accepted now as far as the
        // registered facts go (sink room): a column blocked by a full return
        // ring or drain queue must not be followed by a speculated PRE, which
        // would fail its class check and cost the pair a cycle each time.
        w_spec_vld  = 1'b0;
        w_spec_cls  = CL_NONE;
        w_spec_pair = w_win_pair;
        w_spec_x    = 1'b0;
        for (int p = 0; p < NPAIR; p++)
            w_succ_vec[p] = GATED_ROW && w_cand[p].vld && w_cand[p].gated && w_cand[p].gsoon
                         && w_cand[p].hit && (p[0] == w_win_pair[0]);
        if ((LA > 0) && w_win_vld
            && ((w_win_cls != CL_COL) || (w_win_pair[0] ? w_wr_sink_ok : rd_issue_ready_i))) begin
            // ACT -> COL and PRE -> ACT: never under REC_LOCK (MC-043, the
            // no-speculation ruling). Measured dead on the whole char suite
            // (285 cells cycle-identical with and without: tRCD and tRP are
            // 2 clocks at 75 MHz, above LA_SHORT = 1); the decode requests
            // the next command itself. REC_LOCK = 0 keeps both.
            if (!REC_LOCK && (w_win_cls == CL_ACT) && (t_rcd_i <= 8'(LA_SHORT))) begin
                w_spec_vld = 1'b1; w_spec_cls = CL_COL;
            end else if (!REC_LOCK && (w_win_cls == CL_PRE) && (t_rp_i <= 8'(LA_SHORT))) begin
                w_spec_vld = 1'b1; w_spec_cls = CL_ACT;
            // last COL -> PRE: never under REC_LOCK (MC-043, the Micro
            // Architect's no-speculation ruling for the record uarch). The
            // speculated PRE took the MAIN slot the cycle after the column,
            // ahead of the columns waiting there (defaults
            // col_major_interleaved_bl8: 214 such PREs, every one with a
            // column available). Under the records the PRE is the decode's
            // own request once the bank's head record is a miss, and it rides
            // the row lane beside a column like any row command. REC_LOCK = 0
            // keeps it (bit-identical to the per-burst cores).
            end else if (!REC_LOCK && (w_win_cls == CL_COL) && !w_win_ap_policy
                         && !w_win_bsr && !w_win_bempty
                         && !w_hit[w_win_pair ^ 1]
                         && ((w_win_pair[0] ? t_wr_i : t_rtp_i) <= 8'(LA_SHORT))) begin
                w_spec_vld = 1'b1; w_spec_cls = CL_PRE;
            end else if ((w_win_cls == CL_COL) && w_win_bsr && w_win_hit
                         // GATED_ROW (an in-order store, MC-051): its
                         // behind_same_row spans the whole queue (the AP term),
                         // so the pair's next record is the entry behind only
                         // when behind_empty says that entry is in this bank
                         && (!GATED_ROW || !w_win_bempty)
                         // REC_LOCK: only a column that can fire (its gate
                         // open): a gate-soon winner whose gate stayed shut
                         // was re-speculated forever (bound test, SEED 34418)
                         && w_cok[w_win_pair]
                         && !w_win_ap_policy
                         && (t_ccd_i <= 8'(LA_SHORT)) && (!w_other_req || w_lk_spec)) begin
                // COL -> COL on the same row, same pair, when nobody else is
                // asking: covers the cycle in which the record's hit is still
                // stale after the ACT (decode cannot request yet) and the
                // steady one-column-per-cycle stream. With other requesters
                // the arbiter interleaves them instead (no starvation).
                // The candidate's own RECORDED hit is required: behind_same_row
                // says the entry behind the candidate shares ITS row, so after
                // the last column of a row the next entry (a miss) carries
                // behind_same_row = 1 for the row after it, and a speculation
                // keyed on that flag alone re-loaded a column for the pair
                // every cycle while the decode's PRE never won (a 351k-cycle
                // write hang on col_major).
                w_spec_vld = 1'b1; w_spec_cls = CL_COL;
            end else if (GATED_ROW && (w_win_cls == CL_COL) && w_win_bempty && (|w_succ_vec)
                         && (t_ccd_i <= 8'(LA_SHORT))) begin
                // COL -> COL across banks in an in-order store (MC-051): the
                // winner's next entry is in another bank and is shown as its
                // direction's gate-soon row hit. If the winner fires, that
                // entry is the head next cycle (the records are exact), so it
                // is the next winner without a select stage; if the winner
                // waits, the held winner keeps priority over any speculation
                // (w_hold_next). The fire re-checks the exact record (w_cok,
                // hit), so a wrong guess costs one cycle. Half-burst pairs
                // over two threads switch bank on every entry: two cycles per
                // switch held them at 0.5x granite (2026-12-23).
                // Taken ONLY when the winner's column fires this cycle
                // (w_spec_take): otherwise the successor became the winner,
                // its own prepare record (behind_empty, gsoon) matched this
                // branch again, and it re-speculated itself every cycle while
                // the head was never picked (half_pair_thr8 deadlock).
                w_spec_vld  = 1'b1;
                w_spec_cls  = CL_COL;
                w_spec_x    = 1'b1;
                w_spec_pair = oh_enc(w_succ_vec);
            end
        end
    end

    // ---- DUAL_ISSUE row lane: pick (registers only) ---------------------
    // Rideable: a row request (after the stale mask and the sink check, the
    // same w_req_row the main select reads) whose bank has NO column request
    // in either direction. A bank with columns pending is streaming an open
    // row: an ACT there is impossible and a PRE there is the courtesy case
    // the main slot keeps. The main winner's bank is not excluded here either
    // (the compare against r_win_pair was 26 of the 29 failing endpoints of
    // the second sys100 build): the fire stage's clash term blocks a pick on
    // that bank for the cycle and the lane re-picks. ACT before PRE (the
    // arbiter's order), then the age tie-break and the rotor inside the
    // class -- the same rr_onehot the main sets use.
    //
    // The main lane's own fresh row pick is NOT excluded here (it was, from
    // w_sel_src, until the sys100 build of 2026-11-12: that put this pick
    // behind the main select's cone and the path missed by 1.7 ns). The two
    // lanes may load one pair in the same cycle; the fire stage's clash term
    // (the registered main winner's bank) then blocks the lane for that cycle
    // and the lane re-picks, one cycle later than the exclusion gave. A fresh
    // main row pick only happens when no column can fire, a cycle the lane
    // could not have used anyway.
    // The lane (mc_row_lane, MC-028) is instantiated with the fire stage
    // below; what stays here is this core's direction split of "a column is
    // pending somewhere", which the main select combines with its direction
    // gate (w2_any_col_ok, MC-017) -- reading w_xdir_ok inside the lane would
    // close a block-level cycle with the select.
    logic [NPAIR-1:0] w2_live, w2_row_req, w2_act_req, w2_pre_req, w2_col_pend;
    generate if (DUAL_ISSUE) begin : g_lane2_pick
        always_comb begin
            for (int p = 0; p < NPAIR; p++) begin
                w2_live[p]     = r_req[p] && !r_self_stale[p];
                w2_row_req[p]  = w2_live[p] && !r_is_col[p];
                w2_act_req[p]  = w2_row_req[p] && (r_cls[p] == CL_ACT);
                w2_pre_req[p]  = w2_row_req[p] && (r_cls[p] == CL_PRE);
                w2_col_pend[p] = w2_live[p] &&  r_is_col[p];
            end
            w2_col_cur = 1'b0; w2_col_oth = 1'b0;
            for (int p = 0; p < NPAIR; p++)
                if (w2_col_pend[p]) begin
                    if (p[0] == r_dir) w2_col_cur = 1'b1; else w2_col_oth = 1'b1;
                end
        end
    end else begin : g_no_lane2_pick
        assign w2_live = '0; assign w2_row_req = '0; assign w2_act_req = '0;
        assign w2_pre_req = '0; assign w2_col_pend = '0;
        assign w2_col_cur = 1'b0; assign w2_col_oth = 1'b0;
    end endgenerate

    // ======================================================================
    // Stage 3: fire -- the live JEDEC authority
    // ======================================================================
    // Registered image for the refresh override's drain scan (advisory; the
    // override's PRE re-checks the live pre gate).
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0] r_row_act, r_pre_rdy;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_row_act <= '0; r_pre_rdy <= '0;
        end else begin
            r_row_act <= bank_row_active_i;
            r_pre_rdy <= bank_pre_ready_la_i;
        end
    )

    // ---- maintenance / refresh / init override (verbatim from mc_bank_sched)
    logic w_any_active, w_rfsh_pre_found;
    logic [BKW-1:0] w_rfsh_pre_bank;
    // REC_LOCK, the refresh drain (MC-043 col_major_interleaved read loss):
    // banks this refresh episode's override PREs have closed, or the one the
    // registered override PRE is closing now. The drain search and the
    // "any bank open" test skip them: the registered row image lags a PRE by
    // a cycle, so the search re-found the bank it had just closed and the
    // drain spent ~3 cycles per bank (25 per REF with the record store's 8
    // pre-opened rows, against i29's 5 with 2.4). Driven in g_ovr_reg; '0
    // without REC_LOCK.
    logic [NUM_BANKS-1:0] w_drn_excl;
    always_comb begin
        w_any_active     = |(r_row_act[RK0] & ~w_drn_excl);
        w_rfsh_pre_found = 1'b0;
        w_rfsh_pre_bank  = '0;
        for (int j = NUM_BANKS-1; j >= 0; j--)
            if (r_row_act[RK0][j] && r_pre_rdy[RK0][j] && !w_drn_excl[j]) begin
                w_rfsh_pre_found = 1'b1;
                w_rfsh_pre_bank  = BKW'(j);
            end
    end

    // Read-return window: never grant REF while a read is between this
    // scheduler and the aligner's last captured word (the aligner's modulo
    // framing has no resync; MC-003 2026-10-15).
    logic r_rd_pipe_busy;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn))            r_rd_pipe_busy <= 1'b0;
        else if (rd_issue_valid_o)             r_rd_pipe_busy <= 1'b1;
        else if (!rd_ret_busy_i)               r_rd_pipe_busy <= 1'b0;
    )
    logic w_rdret_busy;
    assign w_rdret_busy = r_rd_pipe_busy || rd_ret_busy_i;

    // Demand-ACT fire history: the registered row image lags a fire by one
    // cycle, so a REF request in that window would grant with a bank open
    // at the device (MC-003 2026-10-17).
    logic           r_actfire0;
    logic [BKW-1:0] r_actfire0_bank;

    // All-idle gates on the LIVE activate-ready bits: a bank is ready for REF
    // (or any maintenance) exactly when it is ready for an ACT -- row closed
    // AND tRP since its PRE AND tRC since its ACT. The registered row image
    // alone met tRP only by the accident of two register stages (tRP = 2).
    // Pending demand does NOT block refresh (the override has priority and a
    // head that cannot fire would otherwise deadlock REFab).
    logic w_all_act_ready, w_rdret_gate;
    assign w_all_act_ready = &bank_act_ready_i[RK0];
    assign w_rdret_gate    = REF_WAIT_RD_RETURN && w_rdret_busy;
    logic w_ref_safe, w_refpb_safe, w_maint_safe;
    assign w_ref_safe   = w_all_act_ready && !r_actfire0
                       && !w_rank_busy && !w_rdret_gate && !w_maint_quiet;
    assign w_refpb_safe = bank_act_ready_i[RK0][refresh_bank_i] && !w_rank_busy && !w_rdret_gate && !w_maint_quiet
                       && !(r_actfire0 && (r_actfire0_bank == refresh_bank_i));
    // maint_busy_i is NOT a term here (memory-controllers BUG-015): it blocks
    // demand only, the FR-FCFS contract (mc_cmd_arb_frfcfs "demand-class
    // block"). The maintenance requester is its source -- mc_lpddr2_dq_cal
    // raises it from CAL_WAIT_GRANT32 on -- so gating the grant on it meant
    // a DQ calibration was never granted and demand ACTs stayed blocked
    // until software aborted it. Keeping two maintenance requesters apart is
    // the training plane's job (its port ownership), not this core's.
    assign w_maint_safe = w_all_act_ready && !w_rfc_busy && !w_zq_busy;
    // The generic maintenance port carries the LPDDR2 mode-register commands
    // (MRR for the DQ calibration, MRW for ZQ). An MRR is a read on the data
    // bus, so it also meets a read column's spacing after the last column
    // (memory-controllers BUG-019): BL/2 after a RD (the forward tCCD count)
    // and WL + 1 + BL/2 + tWTR after a WR (the tWTR window, with the fire
    // history that covers its register), JESD209-2F Figures 80 and 81. With
    // every bank idle the row timings normally cover both; this holds for any
    // programmed timing. The ACT fire history covers the row image's lag. ZQ on its own port (HAS_ZQ, DDR3) does not use it.
    logic w_maint_col_ok;            // driven beside the tCCD counter below

    logic        c_ovr_vld;
    dram_op_e    c_ovr_op;
    logic [BKW-1:0] c_ovr_bank;
    logic [ROW_WIDTH-1:0] c_ovr_row;
    logic [COL_WIDTH-1:0] c_ovr_col;
    always_comb begin
        c_ovr_vld  = 1'b0;
        c_ovr_op   = OP_NOP;
        c_ovr_bank = '0;
        c_ovr_row  = '0;
        c_ovr_col  = '0;
        if (!init_done_i) begin
            if (init_cmd_valid_i) begin
                c_ovr_vld  = 1'b1;
                c_ovr_op   = init_cmd_op_i;
                c_ovr_bank = init_cmd_bank_i;
                c_ovr_row  = init_cmd_row_i;
            end else if (w_rq_en && w_rfsh_pre_found && !w_rank_busy) begin
                // restart quiesce: close the open banks (the refresh drain's
                // pick: an open bank whose registered pre-ready is up; the
                // fire re-checks the live one, c_ovr_safe)
                c_ovr_vld  = 1'b1;
                c_ovr_op   = OP_PRE;
                c_ovr_bank = w_rfsh_pre_bank;
            end
        end else if (refresh_req_i || refresh_drain_i) begin
            if (refresh_kind_i) begin
                if (r_row_act[RK0][refresh_bank_i]) begin
                    if (r_pre_rdy[RK0][refresh_bank_i]) begin
                        c_ovr_vld  = 1'b1;
                        c_ovr_op   = OP_PRE;
                        c_ovr_bank = refresh_bank_i;
                    end
                end else if (w_refpb_safe) begin
                    c_ovr_vld  = 1'b1;
                    c_ovr_op   = OP_REFPB;
                    c_ovr_bank = refresh_bank_i;
                end
            end else if (w_any_active) begin
                if (w_rfsh_pre_found) begin
                    c_ovr_vld  = 1'b1;
                    c_ovr_op   = OP_PRE;
                    c_ovr_bank = w_rfsh_pre_bank;
                end
            end else if (w_ref_safe) begin
                c_ovr_vld = 1'b1;
                c_ovr_op  = OP_REF;
            end
        end else if (w_close_req && w_any_active) begin
            if (w_rfsh_pre_found) begin
                c_ovr_vld  = 1'b1;
                c_ovr_op   = OP_PRE;
                c_ovr_bank = w_rfsh_pre_bank;
            end
        end else if (HAS_ZQ && zq_req_i) begin
            if (w_maint_safe) begin
                c_ovr_vld = 1'b1;
                c_ovr_op  = OP_ZQCS;
            end
        end else if (maint_req_i && w_maint_safe && w_maint_col_ok) begin
            c_ovr_vld  = 1'b1;
            c_ovr_op   = maint_op_i;
            c_ovr_bank = maint_bank_i;
            c_ovr_row  = maint_row_i;
            c_ovr_col  = maint_col_i;
        end
    end

    // ---- the override the fire stage serves (MC-043 timing round 5) -------
    // REC_LOCK: the refresh / ZQ / maintenance / restart-quiesce override is
    // decided a cycle AHEAD (c_ovr_* above, registered into r_ovr_*) and the
    // fire stage serves the register, re-checking only its LIVE safety
    // (w_ovr_safe: the bank still open and pre-ready for a PRE, every bank
    // activate-ready and no ACT in flight for a REF, the bank for a REFPB,
    // w_maint_safe for ZQ / maintenance). The refresh-bank muxes, the
    // open-bank search and the request priority leave the fire cone, which
    // ends in the record store's issue-version select. Cost: an override
    // fires one cycle after its condition holds, and the candidate formed in
    // the cycle an override fires is dropped (it saw the pre-fire state), so
    // back-to-back overrides (the refresh drain's PREs, PRE -> REF) are one
    // cycle further apart. A registered override that is no longer safe
    // holds the slot for that cycle (no demand fire), as an unsafe PRE
    // already did. The init sequencer's own commands stay combinational
    // (init_cmd_valid_i, its handshake is the fire). 0 = the combinational
    // override, bit for bit.
    typedef enum logic [2:0] {OK_NONE, OK_PRE, OK_REF, OK_REFPB, OK_ZQ, OK_MAINT} ovr_kind_e;
    logic           w_fire;          // the command fire (driven in the fire stage below)
    logic           w_ovr_vld;
    dram_op_e       w_ovr_op;
    logic [BKW-1:0] w_ovr_bank;
    logic [ROW_WIDTH-1:0] w_ovr_row;
    logic [COL_WIDTH-1:0] w_ovr_col;
    logic           w_ovr_reg;       // the override this cycle is the registered one (REC_LOCK)
    ovr_kind_e      r_ovr_kind;
    generate if (REC_LOCK) begin : g_ovr_reg
        logic                 r_ovr_vld;
        dram_op_e             r_ovr_op;
        logic [BKW-1:0]       r_ovr_bank;
        logic [ROW_WIDTH-1:0] r_ovr_row;
        logic [COL_WIDTH-1:0] r_ovr_col;
        logic                 w_init_ovr;
        ovr_kind_e            w_c_kind;
        logic                 w_drn_ep;     // a REFab or maintenance drain episode
        logic [NUM_BANKS-1:0] r_dmask;      // banks its override PREs have closed
        assign w_init_ovr = !init_done_i && init_cmd_valid_i;
        always_comb begin
            w_c_kind = OK_NONE;
            if (c_ovr_vld) begin
                if (!init_done_i)                              w_c_kind = OK_PRE;   // restart quiesce
                else if (refresh_req_i || refresh_drain_i)
                    w_c_kind = (c_ovr_op == OP_PRE) ? OK_PRE : (c_ovr_op == OP_REFPB) ? OK_REFPB : OK_REF;
                else if (HAS_ZQ && zq_req_i)                   w_c_kind = (c_ovr_op == OP_PRE) ? OK_PRE : OK_ZQ;
                else                                           w_c_kind = (c_ovr_op == OP_PRE) ? OK_PRE : OK_MAINT;
            end
        end
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) begin
                r_ovr_vld  <= 1'b0;
                r_ovr_op   <= OP_NOP;
                r_ovr_bank <= '0;
                r_ovr_row  <= '0;
                r_ovr_col  <= '0;
                r_ovr_kind <= OK_NONE;
            end else begin
                // the candidate formed while the registered override fires
                // saw the state before it: drop it, re-decide next cycle --
                // except a refresh drain's next PRE or its REF, formed with
                // the firing PRE's bank excluded (w_drn_excl): it stands, so
                // the drain issues one PRE per cycle (the fire re-checks the
                // live safety, w_ovr_safe, as for any registered override)
                r_ovr_vld  <= c_ovr_vld && !w_init_ovr
                              && !(w_fire && w_ovr_reg
                                   && !(w_drn_ep && (r_ovr_kind == OK_PRE)
                                        && ((c_ovr_op == OP_PRE) || (c_ovr_op == OP_REF))));
                r_ovr_op   <= (c_ovr_op == OP_NOP) ? OP_NOP : c_ovr_op;
                r_ovr_bank <= c_ovr_bank;
                r_ovr_row  <= c_ovr_row;
                r_ovr_col  <= c_ovr_col;
                r_ovr_kind <= w_c_kind;
            end
        )
        assign w_ovr_reg  = !w_init_ovr && r_ovr_vld;
        // the refresh episode's drained banks (see w_drn_excl)
        assign w_drn_ep = init_done_i && ((refresh_req_i || refresh_drain_i) ? !refresh_kind_i
                                                                             : w_close_req);
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) r_dmask <= '0;
            else if (!w_drn_ep)         r_dmask <= '0;
            else if (w_fire && w_ovr_reg && (r_ovr_kind == OK_PRE))
                r_dmask <= r_dmask | (NUM_BANKS'(1) << r_ovr_bank);
        )
        assign w_drn_excl = w_drn_ep ? (r_dmask | ((r_ovr_vld && (r_ovr_kind == OK_PRE))
                                                   ? (NUM_BANKS'(1) << r_ovr_bank) : '0))
                                     : '0;
        assign w_ovr_vld  = w_init_ovr || r_ovr_vld;
        assign w_ovr_op   = w_init_ovr ? init_cmd_op_i   : r_ovr_op;
        assign w_ovr_bank = w_init_ovr ? init_cmd_bank_i : r_ovr_bank;
        assign w_ovr_row  = w_init_ovr ? init_cmd_row_i  : r_ovr_row;
        assign w_ovr_col  = w_init_ovr ? '0              : r_ovr_col;
    end else begin : g_ovr_now
        assign w_drn_excl = '0;
        assign w_ovr_reg  = 1'b0;
        assign w_ovr_vld  = c_ovr_vld;
        assign w_ovr_op   = c_ovr_op;
        assign w_ovr_bank = c_ovr_bank;
        assign w_ovr_row  = c_ovr_row;
        assign w_ovr_col  = c_ovr_col;
        assign r_ovr_kind = OK_NONE;
    end endgenerate

    // ---- the winner's live view -----------------------------------------
    logic [BKW-1:0]  w_sel_bank;
    logic            w_sel_is_wr;
    logic            w_sel_hit, w_sel_row_act;
    logic            w_fis_col, w_fis_act, w_fis_pre;
    assign w_sel_bank    = BKW'(w_win_pair >> 1);
    assign w_sel_is_wr   = w_win_pair[0];
    logic [PTRW-1:0] w_sel_slot;
    assign w_sel_slot    = PTRW'(w_sel_cand.slot);
    assign w_sel_cand    = w_cand[w_win_pair];
    assign w_sel_hit     = w_hit [w_win_pair];
    assign w_sel_row_act = bank_row_active_i[RK0][w_sel_bank];
    assign w_fis_col     = (w_win_cls == CL_COL);
    assign w_fis_act     = (w_win_cls == CL_ACT);
    assign w_fis_pre     = (w_win_cls == CL_PRE);

    // direction turnarounds: 1-deep fire history + the global windows
    logic r_wrfire0, r_rdfire0;

    // FORWARD tCCD counter (see the t_ccd_i port note)
    logic [7:0] r_tccd_fwd;
    logic       w_tccd_fwd_ok, w_dmd_fire, w_col_fire_now;
    assign w_tccd_fwd_ok  = (r_tccd_fwd == 8'd0);
    assign w_col_fire_now = w_dmd_fire && w_fis_col;
    // A mode register write (ZQ) waits for a read's data as well: RL +
    // tDQSCK(max) + BL/2 from the RD (JESD209-2F 5.13), at most 22 CK. One
    // fixed bound for every maintenance command, taken in MC cycles (1 to 4 CK
    // each); maintenance is too rare for the slack to matter.
    localparam logic [4:0] MAINT_RD_QUIET = 5'd24;
    logic [4:0] r_maint_rdq;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn))             r_maint_rdq <= 5'd0;
        else if (w_col_fire_now && !w_sel_is_wr) r_maint_rdq <= MAINT_RD_QUIET;
        else if (r_maint_rdq != 5'd0)            r_maint_rdq <= r_maint_rdq - 5'd1;
    )
    assign w_maint_col_ok = w_tccd_fwd_ok && twtr_ok_i && !r_wrfire0 && !r_actfire0
                         && (r_maint_rdq == 5'd0);
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn))  r_tccd_fwd <= 8'd0;
        else if (w_col_fire_now)
            r_tccd_fwd <= (t_ccd_i > 8'd1) ? (t_ccd_i - 8'd1) : 8'd0;
        else if (r_tccd_fwd != 8'd0) r_tccd_fwd <= r_tccd_fwd - 8'd1;
    )

    // class still applies and timers open -> fire; otherwise the winner is
    // simply re-arbitrated next cycle (no hold: the winner register loads
    // every cycle, so no fire-cone term sits on its load path)
    logic w_class_ok, w_timer_ok, w_blocked, w_dmd_ok;
    // demand may fire only once init is done, on every build (memory-
    // controllers BUG-016; the FR-FCFS contract). It was
    // `!w_rq_en || init_done_i`: with RESTART_QUIESCE off (pumice's and
    // granite's default) a queued ACT / column / timeout PRE fired in the
    // waits between init commands, at power-up and on a runtime restart.
    // The quiesce knob now decides only whether open banks are closed first.
    logic w_dmd_en;
    assign w_dmd_en = init_done_i;
    always_comb begin
        w_class_ok = 1'b0;
        w_timer_ok = 1'b0;
        w_blocked  = w_ref_dmd_block[w_sel_bank] || w_rfc_dmd_block[w_sel_bank];
        if (w_fis_col) begin
            // the write sink re-check: registers only (see the port note).
            // No live store state here: a merge target is never a
            // schedulable record (the store admits merges only into
            // entries still filling), so the record is the whole truth.
            w_class_ok = w_sel_cand.vld && w_sel_hit && w_cok[w_win_pair]
                      && (!w_sel_is_wr || wr_commit_ready_now_i)
                      // REC_LOCK (MC-043 package 5): the read sink re-check.
                      // On the record store a read's return ticket is taken
                      // AT ISSUE, so rd_issue_ready_i is the return ring's
                      // room and can close between the request stage's sink
                      // check and the fire (a held winner, a COL -> COL
                      // speculation). Without this a read column reached the
                      // DRAM with no ticket ("DFI return beat with NO ticket
                      // in flight"). Off the record store the ready is the
                      // issue FIFO's room, never closed: bit-identical.
                      && (!REC_LOCK || w_sel_is_wr || rd_issue_ready_i);
            w_timer_ok = bank_rdwr_ready_i[RK0][w_sel_bank] && w_tccd_fwd_ok
                      && (w_sel_is_wr ? (trtw_ok_i && !r_rdfire0)
                                      : (twtr_ok_i && !r_wrfire0));
        end else if (w_fis_act) begin
            w_class_ok = w_sel_cand.vld && !w_sel_row_act && !w_rank_busy && !maint_busy_i;
            w_timer_ok = bank_act_ready_i[RK0][w_sel_bank] && tfaw_ok_i[RK0] && trrd_ok_i[RK0];
        end else if (w_fis_pre) begin
            w_class_ok = w_sel_cand.vld && w_sel_row_act && !w_sel_hit;
            w_timer_ok = bank_pre_ready_i[RK0][w_sel_bank];
        end
        w_dmd_ok   = w_win_vld && w_class_ok && !w_blocked && w_timer_ok && w_dmd_en;
    end
    // The winner's bank timer, as the lookahead sees it (registers only):
    // bounds the hold to a timer that opens within the pipe depth. A bank
    // gated longer than that (the contract bench's gate, a per-bank refresh)
    // releases the winner so the next requester fires instead; the decode
    // re-presents it when its lookahead opens.
    logic w_win_la_ok;
    always_comb begin
        w_win_la_ok = 1'b0;
        if (w_fis_col)      w_win_la_ok = bank_rdwr_ready_la_i[RK0][w_sel_bank];
        else if (w_fis_act) w_win_la_ok = bank_act_ready_la_i [RK0][w_sel_bank];
        else if (w_fis_pre) w_win_la_ok = bank_pre_ready_la_i [RK0][w_sel_bank];
    end
    // hold: the effective winner was a valid, applicable, unblocked request
    // whose bank opens within the pipe depth and that did not fire (tCCD /
    // turnaround / cmd_ready closed, or the override took the slot) -- serve
    // it again next cycle. A winner whose class no longer applies, that is
    // demand-blocked, or whose bank is gated beyond the lookahead is released
    // and the decode re-presents it.
    logic             w_hold_next;
    // A held winner that is a column of the OTHER direction, waiting on the
    // turnaround timer, yields as soon as the current direction has a column
    // pending again (trace 2026-10-26, cycles 63343-63347: the read column
    // was picked in the one cycle the writer's next entry was not yet
    // visible, then HELD through tWTR while the writer's column sat ready
    // from the next cycle on; after it fired the writer paid tRTW ~21, one
    // flip per column). Dropping the hold re-runs the select, which takes
    // the current direction's column; the other direction keeps its turn
    // when nothing in the current direction is pending.
    logic             w_win_xdir_col;
    assign w_win_xdir_col = w_win_vld && (w_win_cls == CL_COL) && (w_sel_is_wr != r_dir)
                         && (r_dir ? w_wr_col_pend : w_rd_col_pend) && !w_dir_batch_done;
    assign w_hold_next = w_win_vld && w_class_ok && !w_blocked && w_win_la_ok && !w_dmd_fire
                      && !w_win_xdir_col;

    logic w_ovr_safe;
    // REC_LOCK: the registered override re-checks its live safety (see the
    // override block); otherwise only a PRE's pre-ready, as before
    always_comb begin
        if (!w_ovr_reg)
            w_ovr_safe = (w_ovr_op == OP_PRE) ? bank_pre_ready_i[RK0][w_ovr_bank] : 1'b1;
        else
            case (r_ovr_kind)
                OK_PRE:   w_ovr_safe = bank_row_active_i[RK0][w_ovr_bank] && bank_pre_ready_i[RK0][w_ovr_bank];
                OK_REF:   w_ovr_safe = w_ref_safe;
                OK_REFPB: w_ovr_safe = bank_act_ready_i[RK0][w_ovr_bank] && !w_rank_busy && !w_rdret_gate
                                    && !w_maint_quiet
                                    && !(r_actfire0 && (r_actfire0_bank == w_ovr_bank));
                OK_ZQ:    w_ovr_safe = w_maint_safe;
                // a maintenance requester may withdraw (cal_abort) after the
                // override was decided: fire only while it still asks
                // (BUG-015 review; the combinational override reads it live)
                default:  w_ovr_safe = w_maint_safe && w_maint_col_ok && maint_req_i;
            endcase
    end

    // Background idle-timeout close (mc_page_policy fixed_open): the lowest
    // priority command -- fires only when neither the override nor the demand
    // winner does, against the live row image and pre gate, never on the
    // bank the held winner is about to use.
    logic w_to_pre;
    assign w_to_pre = timeout_pre_req_i && w_dmd_en && !w_ovr_vld && !w_dmd_ok
                   && bank_row_active_i[RK0][timeout_pre_bank_i]
                   && bank_pre_ready_i[RK0][timeout_pre_bank_i]
                   && !w_ref_dmd_block[timeout_pre_bank_i] && !w_rfc_dmd_block[timeout_pre_bank_i]
                   && !(w_win_vld && (w_sel_bank == timeout_pre_bank_i));

    assign w_fire      = cmd_ready_i && (w_ovr_vld ? w_ovr_safe : (w_dmd_ok || w_to_pre));
    assign w_dmd_fire  = w_fire && !w_ovr_vld && w_dmd_ok;
    assign cmd_valid_o = w_fire;
    logic w_to_fire;
    assign w_to_fire   = w_fire && !w_ovr_vld && !w_dmd_ok;
    assign cmd_timeout_pre_o = w_to_fire;

    // ---- DUAL_ISSUE row lane: fire (the live gate, beside the main fire) ---
    // The lane fires only beside a main-lane COLUMN fire this cycle (so it
    // is in a free slot with no override active by construction, never
    // beside a main row command or the timeout PRE: one row command per
    // word, one ACT per cycle for tRRD / tFAW, and never into an idle main
    // slot -- see the header), never to the main winner's bank, and re-checks
    // its class and the live timers exactly as the main fire does. It HOLDS
    // while the class applies, the bank is not demand-blocked and the
    // lookahead says the timer opens within the pipe; otherwise it is
    // released and the decode re-presents it.
    logic [BKW-1:0] w2_bank;
    logic           w2_is_wr, w2_act, w2_core_ok;
    mc_head_rec_t   w2_rec;
    always_comb begin
        w2_is_wr   = r2_pair[0];
        w2_rec     = w_cand[r2_pair];
        // this core's gate terms; the lane adds the bank state (closed for an
        // ACT, open for a PRE), the timers, tRRD / tFAW and the refresh busy
        w2_core_ok = w_dual && w2_rec.vld
                  && !(w_ref_dmd_block[w2_bank] || w_rfc_dmd_block[w2_bank])
                  && !(w_win_vld && (w2_bank == w_sel_bank))
                  && (w2_act ? !maint_busy_i : !w_hit[r2_pair]);
    end
    generate if (DUAL_ISSUE) begin : g_lane2
        mc_row_lane #(
            .NUM_BANKS    (NUM_BANKS),
            .ACT_SAME_DIR (1'b0)     // an ACT in either direction
        ) u_row_lane (
            .aclk                (aclk),
            .aresetn             (aresetn),
            .en_i                (w_dual),
            .act_req_i           (w2_act_req),
            .pre_req_i           (w2_pre_req),
            .col_pend_i          (w2_col_pend),
            .ride_wr_i           (r_dir),        // the batch direction
            .load_en_i           (w_dual),
            .aged_i              (w_req_aged_lane),
            .below_i             (w_below_mask),
            .upd_i               (1'b1),
            .bank_row_active_i   (bank_row_active_i[RK0]),
            .bank_act_ready_i    (bank_act_ready_i[RK0]),
            .bank_pre_ready_i    (bank_pre_ready_i[RK0]),
            .closing_i           ('0),
            .tfaw_ok_i           (tfaw_ok_i[RK0]),
            .trrd_ok_i           (trrd_ok_i[RK0]),
            .rfc_busy_i          (w_rank_busy),
            .core_ok_i           (w2_core_ok),
            .core_fire_i         (w_col_fire_now),
            .ride_any_o          (w2_ride),
            .ride_act_o          (),
            .ride_pre_o          (),
            .load_o              (w2_load),
            .pick_onehot_o       (w2_pick_onehot),
            .pick_pair_o         (),
            .pick_act_o          (),
            .vld_o               (),          // the lane's held-request valid: read by nothing here (pumice TASK-063 cleanup)
            .pair_o              (r2_pair),
            .bank_o              (w2_bank),
            .act_o               (w2_act),
            .fire_o              (w2_fire),
            .act_fire_o          (w2_act_fire),
            .pre_fire_o          (w2_pre_fire),
            .hold_o              (w2_hold)
        );
    end else begin : g_no_lane2
        assign w2_ride = 1'b0; assign w2_load = 1'b0; assign w2_pick_onehot = '0;
        assign r2_pair = '0;   assign w2_bank = '0; assign w2_act = 1'b0;
        assign w2_fire = 1'b0; assign w2_act_fire = 1'b0; assign w2_pre_fire = 1'b0; assign w2_hold = 1'b0;
    end endgenerate
    always_comb begin
        // The lane's pair is masked from the main select the cycle after it
        // is loaded and the cycle after it fires (as a main-lane row command
        // is), and while it is HELD only as long as a column request is
        // pending somewhere -- i.e. while the main lane has something else to
        // take and this pair will ride beside it. With no column pending the
        // held pair is NOT masked: the main select takes it as its own row
        // pick (the lane then sees the clash and re-picks). Masking a held
        // pair unconditionally deadlocked the lane once it could fire only
        // beside a column: a row with nothing to ride waited for a refresh
        // (mixed in sim fell to 16 MB/s, 2026-11-12).
        w2_stale_nxt = ((w2_hold && w2_any_col_ok) ? (NPAIR'(1) << r2_pair) : w2_load ? w2_pick_onehot : '0)
                     | (w2_fire ? (NPAIR'(1) << r2_pair) : '0);
    end

    // ---- payload ----------------------------------------------------------
    // the backend's flat slot fields as arrays (wires only; see the index note below)
    logic [ROW_WIDTH-1:0] w_wr_slot_row [NUM_ENTRIES], w_rd_slot_row [NUM_ENTRIES];
    logic [COL_WIDTH-1:0] w_wr_slot_col [NUM_ENTRIES], w_rd_slot_col [NUM_ENTRIES];
    always_comb begin
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            w_wr_slot_row[i] = wr_slot_row_i[i*ROW_WIDTH +: ROW_WIDTH];
            w_rd_slot_row[i] = rd_slot_row_i[i*ROW_WIDTH +: ROW_WIDTH];
            w_wr_slot_col[i] = wr_slot_col_i[i*COL_WIDTH +: COL_WIDTH];
            w_rd_slot_col[i] = rd_slot_col_i[i*COL_WIDTH +: COL_WIDTH];
        end
    end
    // the row lane's outputs (its ACT row is the same slot lookup as the main lane's)
    generate if (DUAL_ISSUE) begin : g_lane2_out
        logic [PTRW-1:0] w2_slot;
        assign w2_slot    = PTRW'(w2_rec.slot);
        assign row2_act_o  = w2_act_fire;
        assign row2_pre_o  = w2_pre_fire;
        assign row2_bank_o = w2_bank;
        assign row2_row_o  = w2_is_wr ? w_wr_slot_row[w2_slot] : w_rd_slot_row[w2_slot];
    end else begin : g_no_lane2_out
        assign row2_act_o = 1'b0; assign row2_pre_o = 1'b0;
        assign row2_bank_o = '0;  assign row2_row_o = '0;
        wire _unused_lane2 = &{1'b0, w2_fire, w2_hold, w2_stale_nxt, w2_is_wr};
    end endgenerate
    // Auto-precharge: the runtime page policy owns it when enabled (static
    // open / close / fixed_open); otherwise the build policy, or the exact
    // close-on-drain term.
    logic w_sel_ap, w_sel_ap_pol;
    // the column's same-row siblings: its own direction behind it, the other
    // direction's head (AP_DRAIN_ARMED / AP_SIBLING_HOLD)
    logic w_sel_sib;
    assign w_sel_sib = w_sel_cand.behind_same_row || w_hit[w_win_pair ^ 1];
    // REC_LOCK: never on a burst with more of its record behind it (spec
    // section 10 item 9), whatever the page policy: a close-page AP would
    // otherwise close the row under the record's own next burst
    assign w_sel_ap = w_sel_ap_pol && !w_cmore[w_win_pair] && !w_lane_held[w_win_pair];
    assign w_sel_ap_pol = ap_mode_en_i ? ((ap_close_i[w_sel_bank] && !(k_ap_sibling_hold && w_sel_sib))
                                      || (k_ap_drain_armed && k_close_on_drain
                                          && drain_close_ok_i[w_sel_bank]
                                          && !(REC_LOCK && drain_hold_i[w_sel_bank])
                                          && !w_sel_cand.behind_same_row
                                          && !w_hit[w_win_pair ^ 1]))
                    : (((page_policy_i == PAGE_POLICY_CLOSE) && !(k_ap_sibling_hold && w_sel_sib))
                       || (k_close_on_drain && !w_sel_cand.behind_same_row
                           && !(REC_LOCK && drain_hold_i[w_sel_bank])
                           && (!DRAIN_CLOSE_ARMED || drain_close_ok_i[w_sel_bank])
                           && !(ap_conflict_only_i && w_sel_cand.behind_empty
                                && !drain_close_ok_i[w_sel_bank])));

    always_comb begin
        cmd_op_o    = OP_NOP;
        cmd_bank_o  = '0;
        cmd_row_o   = '0;
        cmd_col_o   = '0;
        cmd_ap_o    = 1'b0;
        cmd_extra_o = '0;
        if (w_ovr_vld) begin
            cmd_op_o    = w_ovr_op;
            cmd_bank_o  = w_ovr_bank;
            cmd_row_o   = w_ovr_row;
            cmd_col_o   = w_ovr_col;
            cmd_extra_o = maint_extra_i;
        end else if (!w_dmd_ok && w_to_pre) begin
            cmd_op_o    = OP_PRE;
            cmd_bank_o  = timeout_pre_bank_i;
        end else if (w_win_vld) begin
            cmd_bank_o = w_sel_bank;
            // Array index, not a variable part-select on the flat vector: the
            // part-select synthesizes as a barrel shifter over the whole
            // N x ROW_WIDTH bus (1 538 of this block's 5 407 ASAP7 cells,
            // pumice TASK-056); the array index is an N:1 mux per bit.
            cmd_row_o  = w_sel_is_wr ? w_wr_slot_row[w_sel_slot] : w_rd_slot_row[w_sel_slot];
            cmd_col_o  = w_sel_is_wr ? w_wr_slot_col[w_sel_slot] : w_rd_slot_col[w_sel_slot];
            if (w_fis_act) begin
                cmd_op_o = OP_ACT;
            end else if (w_fis_pre) begin
                cmd_op_o = OP_PRE;
            end else begin
                cmd_ap_o = w_sel_ap;
                cmd_op_o = w_sel_is_wr ? (w_sel_ap ? OP_WRA : OP_WR)
                                       : (w_sel_ap ? OP_RDA : OP_RD);
            end
        end
    end
    assign cmd_rank_o = RKW'(RK0);

    // ---- strobes: storage handshake, grants, timer events -------------------
    assign wr_commit_valid_o = w_dmd_fire && w_fis_col &&  w_sel_is_wr;
    assign wr_commit_slot_o  = PTRW'(w_sel_cand.slot);
    assign rd_issue_valid_o  = w_dmd_fire && w_fis_col && !w_sel_is_wr;
    assign rd_issue_slot_o   = PTRW'(w_sel_cand.slot);
    assign wr_commit_cand_o   = w_fis_col &&  w_sel_is_wr;
    assign rd_issue_cand_o    = w_fis_col && !w_sel_is_wr;
    assign cand_bank_o        = BKW'(w_win_pair >> 1);
    assign cand_second_o      = r_shadow[w_win_pair];

    // A grant is a REF the refresh controller asked for. The init sequence's
    // refreshes pass through the same override (DDR2 init issues two), and
    // the controller banks any grant with no backlog as a PULL-IN credit;
    // two init-time credits silently consumed the first two tREFI ticks
    // after init on every run (pumice ISSUE-022: exactly 2 tREFI soft
    // violations per BANK_PICK run, none on FRFCFS, whose grant is a
    // registered request-side pulse) and left refresh_credit's strict arm
    // one REF short once the core got faster.
    assign refresh_grant_o = w_fire && w_ovr_vld && init_done_i
                          && ((w_ovr_op == OP_REF) || (w_ovr_op == OP_REFPB));
    assign zq_grant_o      = w_fire && w_ovr_vld && (w_ovr_op == OP_ZQCS);
    // REC_LOCK: the registered override's kind names the requester it serves
    assign maint_grant_o   = w_ovr_reg ? (w_fire && (r_ovr_kind == OK_MAINT))
                                       : (w_fire && w_ovr_vld && maint_req_i && (w_ovr_op != OP_PRE)
                                          && !refresh_req_i && !refresh_drain_i
                                          && !(HAS_ZQ && zq_req_i));

    assign evt_act_o  = w_dmd_fire && w_fis_act;
    assign evt_rd_o   = w_dmd_fire && w_fis_col && !w_sel_is_wr;
    assign evt_wr_o   = w_dmd_fire && w_fis_col &&  w_sel_is_wr;
    assign evt_pre_o  = w_fire && (w_ovr_vld ? (w_ovr_op == OP_PRE) : (w_to_fire || w_fis_pre));
    assign evt_ap_o   = w_dmd_fire && w_fis_col && cmd_ap_o;
    assign evt_rank_o = RKW'(RK0);
    assign evt_bank_o = cmd_bank_o;
    assign evt_row_o  = cmd_row_o;

    // ---- next-op hint: what this pair wants next, if its timer is within
    //      the pipe depth (otherwise the lookahead decode lands it) ---------
    // A hop whose timer is SHORTER than the pipe (t < LA, e.g. tRTP = 1 at
    // the LiteDRAM-equivalent profile) cannot land through the arbiter
    // register at all; the arbiter speculates it from the held winner
    // (w_spec_*). A hop with t == LA takes the hint path and lands exactly;
    // longer hops are the decode's.
    logic w_hint_vld;
    cls_e w_hint_cls;
    logic [7:0] w_hop_t;
    always_comb begin
        w_hint_vld = 1'b0;
        w_hint_cls = CL_NONE;
        w_hop_t    = 8'hFF;
        if (w_dmd_fire) begin
            if (w_fis_act) begin
                w_hop_t = t_rcd_i;
                // REC_LOCK: no column hint for a record whose column the
                // decode would not request (same-id gated, gate not soon):
                // the hint outranks the column set, so it took the pick from
                // the chain's next record and failed COLOK at the fire (one
                // idle column slot per record on col_major_interleaved bl4)
                if (w_hop_t <= 8'(LA)) begin w_hint_vld = 1'b1; w_hint_cls = CL_COL; end
            end else if (w_fis_pre) begin
                w_hop_t = t_rp_i;
                if (w_hop_t <= 8'(LA)) begin w_hint_vld = 1'b1; w_hint_cls = CL_ACT; end
            end else if (w_fis_col && !cmd_ap_o
                         && !w_sel_cand.behind_same_row && !w_sel_cand.behind_empty
                         && !w_hit[w_win_pair ^ 1]) begin
                w_hop_t = w_sel_is_wr ? t_wr_i : t_rtp_i;
                if (w_hop_t <= 8'(LA)) begin w_hint_vld = 1'b1; w_hint_cls = CL_PRE; end
            end
        end
        // hops shorter than the pipe are the arbiter's speculation, not a hint
        w_hint_vld = w_hint_vld && !((LA > 0) && (w_hop_t <= 8'(LA_SHORT)));
        // DUAL_ISSUE: the lane's fire hints its pair's next op the same way
        // (ACT -> COL, PRE -> ACT), taken when the main lane raised no hint
        // this cycle (the register below). A lane hop shorter than the pipe
        // has no speculation: the lookahead decode lands it.
        w2_hint_vld = 1'b0;
        w2_hint_cls = CL_NONE;
        if (w2_act_fire && (t_rcd_i <= 8'(LA)) && !((LA > 0) && (t_rcd_i <= 8'(LA_SHORT)))) begin
            w2_hint_vld = 1'b1; w2_hint_cls = CL_COL;
        end else if (w2_pre_fire && (t_rp_i <= 8'(LA)) && !((LA > 0) && (t_rp_i <= 8'(LA_SHORT)))) begin
            w2_hint_vld = 1'b1; w2_hint_cls = CL_ACT;
        end
    end

    // ---- read-priority mode: write starvation (MC-024) -------------------
    // r_wr_wait counts cycles a write head is queued (the registered head
    // records) with no write column fired; it clears on a write column fire
    // or when no write head is queued, and saturates. r_wr_starved is its
    // compare against wr_starve_i, registered, so the next-state branch reads
    // a flop and the compare is off the fire cone.
    logic w_rp, w_wr_starved;
    assign w_rp = HAS_RD_PRIO && rd_prio_en_i;
    generate if (HAS_RD_PRIO) begin : g_rd_prio
        logic [11:0] r_wr_wait;
        logic        r_wr_starved;
        logic        w_wr_queued;
        always_comb begin
            w_wr_queued = 1'b0;
            for (int b = 0; b < NUM_BANKS; b++)
                if (wr_head_i[b].vld) w_wr_queued = 1'b1;
        end
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) begin
                r_wr_wait    <= '0;
                r_wr_starved <= 1'b0;
            end else begin
                // the compare on the counter's NEXT value: a write column
                // fire (or no write queued) clears r_wr_wait at this edge,
                // so the flag clears with it. Loaded from the old count it
                // said "starved" for one cycle after the writes were served:
                // a leftover write right after a DIR_ADAPT starvation turn
                // to the reads, and the rp branch below turned the bus
                // straight back to the writes (memory-controllers ISSUE-018;
                // formal mc_dir_adapt SERVE_RP)
                r_wr_starved <= rd_prio_en_i && (wr_starve_i != 12'd0) && (r_wr_wait >= wr_starve_i)
                                && !(w_col_fire_now && w_sel_is_wr) && w_wr_queued;
                if (w_col_fire_now && w_sel_is_wr)  r_wr_wait <= '0;
                else if (!w_wr_queued)              r_wr_wait <= '0;
                else if (r_wr_wait != 12'hFFF)      r_wr_wait <= r_wr_wait + 12'd1;
            end
        )
        assign w_wr_starved = r_wr_starved;
    end else begin : g_no_rd_prio
        assign w_wr_starved = 1'b0;
        wire _unused_rp = &{1'b0, rd_prio_en_i, wr_starve_i, wr_burst_i};
    end endgenerate

    // ---- DIR_ADAPT: the adaptive switch permission (see the parameter) -----
    generate if (DIR_ADAPT) begin : g_dir_adapt
        logic       w_rd_live, w_wr_live, w_cur_live, w_oth_live;
        logic [5:0] w_wr_depth;
        logic [7:0] w_turn, w_thr, w_turn_new, w_thr_new;
        logic [7:0]  r_cur_idle;
        logic [11:0] r_oth_wait;
        logic        r_stalled, r_starved, r_drain, r_own_blk;
        // r_rd_turn: the bus turned to reads and no read column has fired
        // since. While set the write-drain term may not turn it back
        // (memory-controllers ISSUE-020, Micro Architect 2026-12-16:
        // starvation wins). Without it a deep write queue (r_drain) undid
        // a starvation or stall turn the next cycle, before the read column
        // picked under the old direction could fire: SCHED_DIR_STARVE was no
        // bound while the drain was armed. The other exits stay open -- the
        // reads running dry (!w_cur_live), stalling (r_stalled), the writes'
        // own starvation (r_starved) and the read-priority write-starve turn
        // -- so a read that cannot fire holds the writes out for at most the
        // stall threshold (max(dir_idle, tRTW) + 1 cycles). A latency bound
        // for the reads, not a bandwidth share: with the drain still armed
        // they get about one column per starvation window.
        logic        r_rd_turn;
        always_comb begin
            w_rd_live  = 1'b0; w_wr_live = 1'b0; w_wr_depth = '0;
            for (int b = 0; b < NUM_BANKS; b++) begin
                if (rd_head_i[b].vld) w_rd_live = 1'b1;
                if (wr_head_i[b].vld) w_wr_live = 1'b1;
                w_wr_depth = w_wr_depth + 6'(wr_head_i[b].vld) + 6'(wr_head2_i[b].vld);
            end
            w_cur_live = r_dir ? w_wr_live : w_rd_live;
            w_oth_live = r_dir ? w_rd_live : w_wr_live;
            // the switch costs a turnaround; a drought shorter than it is
            // cheaper to wait out
            w_turn = r_dir ? dir_t_wtr_i : dir_t_rtw_i;
            w_thr  = (dir_idle_i > w_turn) ? dir_idle_i : w_turn;
            // ... and the threshold the direction a turn hands the bus to
            // will hold (static CSRs only)
            w_turn_new = r_dir ? dir_t_rtw_i : dir_t_wtr_i;
            w_thr_new  = (dir_idle_i > w_turn_new) ? dir_idle_i : w_turn_new;
        end
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) begin
                r_cur_idle <= '0; r_oth_wait <= '0;
                r_stalled  <= 1'b0; r_starved <= 1'b0; r_drain <= 1'b0; r_own_blk <= 1'b0;
                r_rd_turn  <= 1'b0;
            end else begin
                // set on a turn to reads that no read column paid for (a
                // read fire under the write direction also turns the bus:
                // that read has had its column); cleared by a read column
                // or any direction back to writes
                if (w_dir_nxt || (w_col_fire_now && !w_sel_is_wr)) r_rd_turn <= 1'b0;
                else if (r_dir)                                     r_rd_turn <= 1'b1;
                if ((w_dir_nxt != r_dir) || (w_col_fire_now && (w_sel_is_wr == r_dir)))
                                                         r_cur_idle <= '0;
                else if (r_cur_idle != 8'hFF)            r_cur_idle <= r_cur_idle + 8'd1;
                if ((w_dir_nxt != r_dir) || !w_oth_live
                    || (w_col_fire_now && (w_sel_is_wr != r_dir)))
                                                         r_oth_wait <= '0;
                else if (r_oth_wait != 12'hFFF)          r_oth_wait <= r_oth_wait + 12'd1;
                // The three flags are the counters' compares one cycle late.
                // A turn clears the counters, so at the turn the flags take
                // the compare on the CLEARED counter (0) under the new
                // direction's threshold. Loaded from the old counters they
                // described the hold that just ended for one cycle, read
                // against the new direction: with the old side still
                // requesting a column, w_adapt_go turned the bus straight
                // back before the new side's column could fire, every
                // dir_starve + 2 cycles, and the waiting side was never
                // served (memory-controllers ISSUE-018; formal
                // mc_dir_adapt SERVE).
                if (w_dir_nxt != r_dir) begin
                    r_stalled <= (w_thr_new == 8'd0);
                    r_own_blk <= (dir_close_i == 4'd0);
                    r_starved <= 1'b0;
                end else begin
                    r_stalled <= (r_cur_idle >= w_thr);
                    r_own_blk <= (r_cur_idle >= 8'(dir_close_i));
                    r_starved <= (dir_starve_i != 12'd0) && (r_oth_wait >= dir_starve_i);
                end
                if ((dir_wr_hi_i == 6'd0) || (w_wr_depth <= dir_wr_lo_i)) r_drain <= 1'b0;
                else if (w_wr_depth >= dir_wr_hi_i)                       r_drain <= 1'b1;
            end
        )
        assign w_adapt_on = dir_adapt_en_i;
        assign w_adapt_starved = dir_adapt_en_i && r_starved;
        // dir_close_excl_i (pumice TASK-063 tweak 2): the close only while
        // the owner has no column request anywhere -- blocked, not merely
        // missing in one bank while it streams hits in others
        assign w_own_blk  = dir_adapt_en_i && r_own_blk && w_cur_live
                         && !(dir_close_excl_i && (r_dir ? w_wr_col_any : w_rd_col_any));
        assign w_adapt_go = w_oth_live
                         && (!w_cur_live || r_stalled || r_starved
                             || (!r_dir && r_drain && !r_rd_turn)
                             || (r_dir && !r_drain && w_dir_batch_done));
    end else begin : g_no_dir_adapt
        assign w_adapt_on = 1'b0;
        assign w_adapt_go = 1'b0;
        assign w_adapt_starved = 1'b0;
        assign w_own_blk  = 1'b0;
        wire _unused_da = &{1'b0, dir_adapt_en_i, dir_wr_hi_i, dir_wr_lo_i, dir_idle_i,
                            dir_starve_i, dir_close_i, dir_close_excl_i, dir_t_rtw_i, dir_t_wtr_i};
    end endgenerate

    // ---- direction register next state ----------------------------------
    // Stick until the current direction runs dry, or the batch cap is hit
    // while the other direction has columns. See the register load below for
    // why an old-direction fire right after a flip does not turn back.
    always_comb begin
        w_dir_nxt       = r_dir;
        w_dir_batch_nxt = r_dir_batch;
        if (w_col_fire_now && (w_sel_is_wr != r_dir) && r_dir_flip) begin
            // the leftover fires; the direction and its batch stand
        end else if (w_col_fire_now && (w_sel_is_wr != r_dir)) begin
            w_dir_nxt       = w_sel_is_wr;
            w_dir_batch_nxt = 8'd1;
        end else if (w_rp && !r_dir && w_wr_starved) begin
            // read priority: a write head has waited wr_starve_i cycles with
            // no write column -- the writes' turn (MC-024). Registered terms.
            w_dir_nxt       = 1'b1;
            w_dir_batch_nxt = '0;
        end else if (w_adapt_on) begin
            // DIR_ADAPT: turn when the policy lets the other side in and it
            // has a column ready (a cross-direction fire also turns, above)
            if (w_adapt_go && (r_dir ? w_rd_col_any : w_wr_col_any)) begin
                w_dir_nxt       = ~r_dir;
                w_dir_batch_nxt = '0;
            end else if (w_col_fire_now && (r_dir_batch != 8'hFF)) begin
                w_dir_batch_nxt = r_dir_batch + 8'd1;
            end
        end else if ((r_dir ? !w_wr_col_pend : !w_rd_col_pend)
                     && (r_dir ? w_rd_col_any : w_wr_col_any)
                     // "drained" is not "has not fired its first column yet":
                     // a direction just handed the register finds its rows
                     // closed (the owner closed them) and has no column
                     // pending for the PRE / ACT it needs first, while the old
                     // direction's columns sit ready -- this branch turned the
                     // bus straight back, 1 972 of 1 979 read turns with zero
                     // columns on the mixed window once the hint was gated
                     // (memory-controllers MC-017, 2026-11-15). The idle hold
                     // that already gates the other direction's columns in
                     // w_xdir_ok gates the drain flip too: a direction with
                     // queued heads that fired a command within DIR_HOLD_IDLE
                     // cycles keeps the register. The cap flip below is not
                     // held: it is the holder's own turn ending.
                     && !w_dir_hold_idle
                     // ... and a direction with a live row request, or whose
                     // row command is the winner this cycle (its request bit
                     // is stale-masked while it is picked), is working toward
                     // its column, not drained: with the lane on, the read
                     // turn's first command (the PRE of the bank the writer's
                     // row held) fired in the cycle the idle hold ran out, one
                     // cycle late for the rule above alone.
                     && !((r_dir ? w_wr_row_any : w_rd_row_any)
                          || (w_win_vld && (w_sel_is_wr == r_dir) && !w_fis_col))) begin
            w_dir_nxt       = ~r_dir;
            w_dir_batch_nxt = '0;
        end else if (r_batch_done && (r_dir ? w_rd_col_any : w_wr_col_any)) begin
            w_dir_nxt       = ~r_dir;
            w_dir_batch_nxt = '0;
        end else if (w_col_fire_now && (r_dir_batch != 8'hFF)) begin
            w_dir_batch_nxt = r_dir_batch + 8'd1;
        end
        w_dir_flip_nxt = (w_dir_nxt != r_dir);
    end

    // DIR_HOLD_IDLE: cycles since the current direction last fired a command
    // (cleared on a flip and on any demand fire of that direction)
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn))                         r_dir_idle <= '0;
        else if ((w_dir_nxt != r_dir)
                 || (w_dmd_fire && (w_sel_is_wr == r_dir))) r_dir_idle <= '0;
        else if (r_dir_idle != 8'hFF)                       r_dir_idle <= r_dir_idle + 8'd1;
    )
    // ---- REC_LOCK: the record lock ------------------------------------------
    // r_win_lock is loaded with the winner, from the same three sources:
    //   hold : the held winner did not fire, so its record did not step: the
    //          lock is re-read from its candidate now (left > 1), which also
    //          follows a candidate that changed record while held;
    //   spec : a column speculated on the held winner's pair: after a COL ->
    //          COL whose column fires now the record has a burst after the
    //          NEXT one iff its left > 2 (w_cmore2); after ACT -> COL (or a
    //          column that did not fire) nothing stepped, left > 1 (w_cmore)
    //          -- formal mc_rec_pick lock caught the ACT -> COL case taking
    //          left > 2;
    //   pick : the picked pair's record, as it will be after this edge: left
    //          > 2 if that pair's column fires now, else left > 1.
    // So in the cycle a record's LAST burst is the winner the lock is clear
    // and the search starts past the pair, as without the lock: a younger
    // record on the same row never inherits the stream. The lock ends, at
    // the load, on:
    //   - the direction batch cap (ruled Q8: the cap wins), through the
    //     direction register: the lock is kept only in the direction that
    //     holds the bus next cycle (w_dir_nxt), and the speculation only in
    //     the one holding it now (r_dir), so the cap's flip ends both. (An
    //     explicit "cap reached with the other side waiting" term was
    //     redundant with that -- its mutant survived every test -- and was
    //     dropped.)
    //   - an aged request of another pair (it wins the age tie-break);
    //   - refresh / maintenance / ZQ / init (the override's demand);
    //   - the MC-037 streak cap (rec_lock_brk_i: the plane's block changes).
    // The COL -> COL speculation (stage 2) keeps the record streaming one
    // column per cycle under the same terms (w_lk_spec): the held winner's
    // record has a burst after this one (w_cmore) and is a column candidate.
    // Every term is a flop, a registered request, an input or the fire
    // (which already selects the winner register's D input).
    // The prediction assumes the pair's candidate stays the same record
    // across the edge. It does except when the pair's candidate moves between
    // the bank's head and its row-hit lane in that very edge (the lane's held
    // hit appears a cycle after the row opens; the head ages): the lock then
    // describes the other record for one cycle, which at worst starts one
    // search at the pair, and the class check drops a stale column pick at
    // the fire (formal mc_rec_pick LOCK_END states the property without that
    // edge; with it, it fails by exactly that one pick).
    // A record lock ends only where the bus direction holds it (w_dir_nxt):
    // a column of the other direction never locks.
    logic             w_lk_aged_win, w_lk_aged_pick, w_lk_end_core;
    logic [NPAIR-1:0] w_lk_after;    // per pair: its record has a burst after its next, after this edge
    logic             w_win_lock_nxt;
    // a locked winner fired a record's last burst: its candidate switched
    // under the lock (package 4 gap (a); see the winner load). Fire cone,
    // read only at the winner's D-input select.
    logic             w_lk_mis;
    assign w_lk_mis = REC_LOCK && w_win_vld && r_win_lock && w_col_fire_now && !w_cmore[w_win_pair];
    always_comb begin
        // r_aged: the registered aged requests (a request the stale mask or a
        // full sink holds back still ends the lock: the lock only yields)
        w_lk_aged_win  = |(r_aged & ~(NPAIR'(1) << w_win_pair));
        w_lk_end_core  = rec_lock_brk_i || refresh_req_i || refresh_drain_i || w_ovr_vld
                      || maint_req_i || (HAS_ZQ && zq_req_i);
        // ... and only in the direction that holds the bus: a column of the
        // other direction (the leftover of a turn, or the first fire that
        // turns it) streams nothing -- a locked stream of the old direction
        // after a cap flip turned the bus straight back (bound test, cap 8)
        w_lk_spec      = REC_LOCK && w_cmore[w_win_pair] && w_cok[w_win_pair]
                      && (w_win_pair[0] == r_dir)
                      && !w_lk_end_core && !w_lk_aged_win;
    end
    // GATED_ROW (an in-order store, MC-051): a speculation only on its
    // winner's fire -- the cross-bank hop on the column's, every other branch
    // on the demand fire. Each branch names the command AFTER the winner, and
    // a winner that neither fired nor was held re-speculated from itself:
    // with tRCD / tRP / tWR within LA_SHORT the chain ACT -> COL -> PRE -> ACT
    // ran on one pair while the fresh pick (another bank's ready column) was
    // never taken (contract cell interleaved_banks_live, SEED 8 and 9, the
    // TB's zero timings). The same chain exists for GATED_ROW = 0 builds;
    // those branches are dead at granite's board clocks (each timing above
    // LA_SHORT) and the per-bank stores break it, so it is left as it was
    // there (filed, MC-051). The fire does not read the speculation: no loop.
    assign w_spec_take = w_spec_vld && (!GATED_ROW || (w_spec_x ? w_col_fire_now : w_dmd_fire));
    // (a block of its own: it reads the pick, which reads w_lk_spec)
    always_comb begin
        w_lk_aged_pick = |(r_aged & ~w_pick_onehot);
        for (int p = 0; p < NPAIR; p++)
            w_lk_after[p] = (w_col_fire_now && (w_win_pair == PAIRW'(p))) ? w_cmore2[p] : w_cmore[p];
        if (w_hold_next)
            w_win_lock_nxt = w_cmore[w_win_pair] && (w_win_pair[0] == w_dir_nxt)
                          && !w_lk_end_core && !w_lk_aged_win;
        else if (w_spec_take)
            w_win_lock_nxt = (w_spec_cls == CL_COL) && w_lk_after[w_win_pair]
                          && (w_win_pair[0] == w_dir_nxt)
                          && !w_lk_end_core && !w_lk_aged_win;
        // a fresh pick locks only a record whose gate is OPEN (w_cok): the
        // decode may request a gate-soon record's column (w_cgs), and a lock
        // on one whose gate then stays shut re-picked it every cycle while
        // its predecessor never fired (bound test, SEED 34418)
        else
            w_win_lock_nxt = w_pick_vld && (w_pick_cls == CL_COL) && |(w_pick_onehot & w_lk_after & w_cok)
                          && (w_pick_pair[0] == w_dir_nxt)
                          && !w_lk_end_core && !w_lk_aged_pick;
    end
    generate if (REC_LOCK) begin : g_rec_lock
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) r_win_lock <= 1'b0;
            else                        r_win_lock <= w_win_lock_nxt;
        )
    end else begin : g_no_rec_lock
        assign r_win_lock = 1'b0;
        wire _unused_lk = &{1'b0, w_win_lock_nxt, w_lk_spec, w_lk_after};
    end endgenerate

    // ---- registered state: winner, rotor, direction, shadow, hint, history --
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_win_vld   <= 1'b0;
            r_win_pair  <= '0;
            r_win_cls   <= CL_NONE;
            r_rotor     <= '0;
            r_dir       <= 1'b0;
            r_dir_batch <= '0;
            r_dir_flip  <= 1'b0;
            r_batch_done <= 1'b0;
            r_shadow    <= '0;
            r_shadow_lu <= '0;
            r_self_stale <= '0;
            r_hint_vld  <= 1'b0;
            r_hint_pair <= '0;
            r_hint_cls  <= CL_NONE;
            r_hint_weak <= 1'b0;
            r_last_was_row <= 1'b0;
            r_wrfire0   <= 1'b0;
            r_rdfire0   <= 1'b0;
            r_wr_col_more <= 1'b0;
            r_rd_col_more <= 1'b0;
            r_actfire0      <= 1'b0;
            r_actfire0_bank <= '0;
        end else begin
            // the effective winner for next cycle, resolved here: the held
            // winner while it waits on a timer, else the short-hop
            // speculation on it, else the arbiter's fresh pick
            if (w_hold_next) begin
                r_win_vld   <= w_win_vld;
                r_win_pair  <= w_win_pair;
                r_win_cls   <= w_win_cls;
            end else if (w_spec_take) begin
                r_win_vld   <= 1'b1;
                r_win_pair  <= w_spec_pair;
                r_win_cls   <= w_spec_cls;
            end else begin
                // REC_LOCK: a locked pair that fired a record's LAST burst
                // had its candidate switch under the lock (the lock is set
                // only for a record with a burst after the next one); its
                // fresh pick searched from that pair and would chain the
                // pair's next record past every waiting pair. Drop such a
                // pick: the rotor already moved past the pair (the fire), so
                // the search resumes there next cycle -- one idle pick, only
                // on a switch.
                r_win_vld   <= w_pick_vld && !(w_lk_mis && (w_pick_pair == w_win_pair));
                r_win_pair  <= w_pick_pair;
                r_win_cls   <= w_pick_cls;
            end
            // its stale mask, from the same three sources (see above), plus
            // the cycle after a column fire that emptied its pair ...
            r_self_stale <= (w_hold_next
                             ? ((w_win_vld && ((w_win_cls != CL_COL) || !w_sel_cand.behind_same_row))
                                ? (NPAIR'(1) << w_win_pair) : '0)
                             : w_spec_take
                             ? (((w_spec_cls != CL_COL) || !w_sel_cand.behind_same_row) ? (NPAIR'(1) << w_win_pair) : '0)
                             : (w_pick_onehot & w_stale_if))
                          // ... or that closed its row (auto-precharge): the pair cannot want
                          // a column for t_rtp / t_wr + t_rp, and its leftover column request
                          // (the record lags the pop by one cycle) otherwise wins the select
                          // from the rotor's start past the fired pair -- a wasted slot, and
                          // the pair's fresh ACT masked from the row lane for the one cycle it
                          // could ride (memory-controllers MC-021 step 4, 2026-11-19: the
                          // four-bank close-page rotation ran 2.17 cycles per beat for 2.0)
                          | ((w_col_fire_now && (w_sel_cand.behind_empty || w_sel_ap)) ? (NPAIR'(1) << w_win_pair) : '0)
                          // ... or that fired a main-lane row command (ROW_FIRE_STALE)
                          | ((k_row_fire_stale && w_dmd_fire && !w_fis_col) ? (NPAIR'(1) << w_win_pair) : '0)
                          | w2_stale_nxt;
            if (w_dmd_fire) r_last_was_row <= !w_fis_col;
            // rotor: past the fired pair; unchanged while the winner waits
            if (w_dmd_fire) r_rotor <= w_win_pair + PAIRW'(1);

            // direction: stick until the current direction runs dry or the
            // batch limit is hit while the other direction has columns.
            // A column of the OLD direction firing the cycle after a flip
            // is the pick made before the flip, still in the fire stage
            // -- not a decision to turn back. Following it undid every cap
            // flip: the old direction got a fresh batch and the other
            // direction's picked column yielded, so with the cap engaged (it
            // was tied to 0 until 2026-10-30) a writer never got the bus
            // while a reader had work (granite TASK-003, concurrent banks:
            // 2048 reads, then 2048 writes).
            // Any flip, not only the cap's (granite TASK-003, 2026-11-01):
            // after a drain flip to reads, the writer's short-hop column
            // picked the cycle before fired and turned the bus straight back
            // to writes with a fresh batch; the picked read then failed tWTR
            // behind that write and was re-picked away. Every write burst
            // end repeated it, the batch never passed 8 and the cap never
            // fired: one writer against two readers (multigen
            // col_major_interleaved) starved a bank's read for the whole
            // write stream, 367 619 cycles on the board.
            r_dir        <= w_dir_nxt;
            r_dir_batch  <= w_dir_batch_nxt;
            r_dir_flip   <= w_dir_flip_nxt;
            // the hold's cap. Symmetric: dir_batch_max_i both ways. Read
            // priority: none on a read hold, wr_burst_i on a write hold. Both
            // compares run on w_dir_batch_nxt in parallel; the mode and
            // w_dir_nxt select (MC-024: the one change on the MC-022 cone).
            r_batch_done <= w_rp
                            ? (w_dir_nxt && (wr_burst_i != 8'd0) && (w_dir_batch_nxt >= wr_burst_i))
                            : ((dir_batch_max_i != 8'd0) && (w_dir_batch_nxt >= dir_batch_max_i));

            // pop shadow (one cycle, one-hot)
            // (EXACT_REC: never set -- the record has already moved on)
            r_shadow <= (!EXACT_REC && w_col_fire_now) ? (NPAIR'(1) << w_win_pair) : '0;
            // (CAM_LOOKUP on a lagged store: the fired candidate was a lane's)
            r_shadow_lu <= ((CAM_LOOKUP != '0) && !EXACT_REC && w_col_fire_now
                            && w_cand_lu[w_win_pair]) ? (NPAIR'(1) << w_win_pair) : '0;

            // next-op hint (one cycle); the lane's when the main lane has none
            r_hint_vld  <= w_hint_vld || w2_hint_vld;
            r_hint_pair <= w_hint_vld ? w_win_pair : w2_hint_vld ? r2_pair : w_win_pair;
            r_hint_cls  <= w_hint_vld ? w_hint_cls : w2_hint_vld ? w2_hint_cls : w_hint_cls;
            // REC_LOCK: the hinted record cannot take its column yet (its
            // same-id gate is shut and not soon): the hint yields to any
            // other column request (w_hint_ok)
            // a column hint for a same-id-GATED record is weak whether or not its
            // gate opens soon (MC-043 multi-id failed picks): a strong gate-soon
            // hint outranked the open columns and failed COLOK when the
            // predecessor's last burst lost its slot to another id. Weak, it
            // still leads when no other column can go (the same-id chain's hop).
            r_hint_weak <= REC_LOCK && (w_hint_vld ? !w_cok[w_win_pair] : !w_cok[r2_pair]);

            r_wrfire0 <= w_col_fire_now &&  w_sel_is_wr;
            r_rdfire0 <= w_col_fire_now && !w_sel_is_wr;
            r_wr_col_more <= w_col_fire_now &&  w_sel_is_wr && w_win_bsr;
            r_rd_col_more <= w_col_fire_now && !w_sel_is_wr && w_win_bsr;
            // a lane ACT never fires beside a main-lane ACT: one bank suffices
            r_actfire0      <= (w_dmd_fire && w_fis_act) || w2_act_fire;
            r_actfire0_bank <= w2_act_fire ? w2_bank : w_sel_bank;
        end
    )

    // t_zqcs_i is consumed by the HAS_ZQ branch only; the winner's aging flag
    // acted in the decode (priority) and is not re-read here.
    wire _unused_pick = &{1'b0, t_zqcs_i, w_sel_cand.age_exceed};

    // ======================================================================
    // Stall-cause attribution (same buckets as the FRFCFS core)
    // ======================================================================
    logic w_any_pending;
    always_comb begin
        w_any_pending = 1'b0;
        for (int b = 0; b < NUM_BANKS; b++)
            if (wr_head_i[b].vld || rd_head_i[b].vld) w_any_pending = 1'b1;
    end
    generate if (HAS_STALL_STATS) begin : g_stall_stats
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            stall_bp_o <= '0; stall_refresh_o <= '0; stall_turnaround_o <= '0;
            stall_tccd_o <= '0; stall_actlimit_o <= '0; stall_banktimer_o <= '0;
            stall_noreq_o <= '0; stall_zq_o <= '0;
        end else if (!w_fire) begin
            if (refresh_req_i || refresh_drain_i)        stall_refresh_o    <= stall_refresh_o + 1;
            else if (!w_any_pending)                     stall_noreq_o      <= stall_noreq_o + 1;
            else if (!cmd_ready_i)                       stall_bp_o         <= stall_bp_o + 1;
            else if (!twtr_ok_i || !trtw_ok_i)           stall_turnaround_o <= stall_turnaround_o + 1;
            else if (!w_tccd_fwd_ok)                     stall_tccd_o       <= stall_tccd_o + 1;
            else if (!tfaw_ok_i[RK0] || !trrd_ok_i[RK0]) stall_actlimit_o   <= stall_actlimit_o + 1;
            else if (HAS_ZQ && w_zq_busy)                stall_zq_o         <= stall_zq_o + 1;
            else                                         stall_banktimer_o  <= stall_banktimer_o + 1;
        end
    )
    end else begin : g_no_stall_stats
        assign stall_bp_o = '0; assign stall_refresh_o = '0; assign stall_turnaround_o = '0;
        assign stall_tccd_o = '0; assign stall_actlimit_o = '0; assign stall_banktimer_o = '0;
        assign stall_noreq_o = '0; assign stall_zq_o = '0;
        wire _unused_ss = &{1'b0, w_any_pending};
    end endgenerate

    // ======================================================================
    // Direction-flip debug: the cause, in the next-state block's order, and
    // the length of the batch that ended, captured when the flip is decided.
    // Read-only on the decision terms; nothing here feeds back.
    // ======================================================================
    logic [1:0] w_dir_cause, r_dir_cause;
    logic [7:0] r_dir_end_batch;
    always_comb begin
        if (w_col_fire_now && (w_sel_is_wr != r_dir) && !r_dir_flip)
            w_dir_cause = 2'd0;
        else if (w_rp && !r_dir && w_wr_starved)
            w_dir_cause = 2'd3;
        else if ((r_dir ? !w_wr_col_pend : !w_rd_col_pend)
                 && (r_dir ? w_rd_col_any : w_wr_col_any))
            w_dir_cause = 2'd1;
        else
            w_dir_cause = 2'd2;
    end
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_dir_cause     <= 2'd0;
            r_dir_end_batch <= 8'd0;
        end else if (w_dir_flip_nxt) begin
            r_dir_cause     <= w_dir_cause;
            r_dir_end_batch <= r_dir_batch;
        end
    )
    assign dbg_dir_flip_o  = r_dir_flip;
    assign dbg_dir_o       = r_dir;
    assign dbg_dir_cause_o = r_dir_cause;
    assign dbg_dir_batch_o = r_dir_end_batch;

    // ---- REC_LOCK (MC-043 hop bubble): the decode's "row just opened" term ----
    // The bank index is an UNSIGNED variable (memory-controllers BUG-013): a
    // size cast keeps its operand's signedness, so BKW'(p >> 1) on the int p
    // was negative for the upper half of the banks -- out of range. Verilator
    // indexed with the bit pattern; Vivado took the LRM's 0 (Synth 8-324), so
    // the term was dead on the FPGA for those banks while live in sim.
    always_comb
        for (int p = 0; p < NPAIR; p++) begin
            automatic logic [BKW-1:0] pb = BKW'(p >> 1);   // the pair's bank
            w_hit_dec[p] = w_hit[p]
                        || (REC_LOCK && r_req[p] && (r_cls[p] == CL_ACT) && w_cand[p].vld
                            && (w_cand[p].slot == r_rslot[p])
                            && bank_row_active_i[RK0][pb] && !r_bank_act_q[pb]
                            && (r_act_wr[pb] == p[0]));
        end
    // r_act_wr (declared with r_bank_act_q): the direction of the bank's
    // last ACT (main lane or row lane); the decode term above only trusts an
    // ACT of the pair's own direction (an ACT for the other direction's row
    // is not this record's)
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_bank_act_q <= '0;
            r_act_wr     <= '0;
        end else begin
            r_bank_act_q <= bank_row_active_i[RK0];
            for (int b = 0; b < NUM_BANKS; b++) begin
                if (w2_act_fire && (BKW'(r2_pair >> 1) == BKW'(b)))        r_act_wr[b] <= r2_pair[0];
                else if (w_dmd_fire && w_fis_act && (w_sel_bank == BKW'(b))) r_act_wr[b] <= w_win_pair[0];
            end
        end
    )

    // ---- REC_LOCK (MC-043): read slots whose row is being opened (see rd_opening_o) ----
    // c27: a slot's row is "being opened" from the cycle its ACT FIRES (main
    // or row lane) for two cycles, until the record's own hit bit shows. It
    // was "the slot's ACT is REQUESTED": a successor then took a gate-soon
    // column request while its predecessor's ACT had not fired; with two
    // such successors the column set never emptied, the ACT never won the
    // select (the row lane rides column fires) and the chain stalled until
    // a refresh broke it (sid_chain char_col_major_interleaved_bl4: 550-cycle
    // gaps, span 9,082 vs c10's 4,831).
    logic [NUM_ENTRIES-1:0] r_rd_opening, r_rd_open1;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_rd_opening <= '0;
            r_rd_open1   <= '0;
        end else begin
            automatic logic [NUM_ENTRIES-1:0] v = '0;
            if (REC_LOCK && w_dmd_fire && w_fis_act && !w_win_pair[0])
                v[PTRW'(w_sel_cand.slot)] = 1'b1;
            if (REC_LOCK && w2_act_fire && !r2_pair[0])
                v[PTRW'(w2_rec.slot)] = 1'b1;
            r_rd_open1   <= v;
            r_rd_opening <= v | r_rd_open1;
        end
    )
    assign rd_opening_o = r_rd_opening;

endmodule : mc_cmd_arb_bank

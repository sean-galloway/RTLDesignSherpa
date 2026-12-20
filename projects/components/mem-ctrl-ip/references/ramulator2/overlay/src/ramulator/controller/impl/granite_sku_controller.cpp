#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <deque>

#include "ramulator/base/param.h"
#include "ramulator/controller/controller_base.h"
#include "ramulator/controller/refresh/i_refresh_manager.h"
#include "ramulator/controller/rowpolicy/i_row_policy.h"
#include "ramulator/dram/dram_spec.h"

namespace Ramulator {

// The granite FPGA SKU as a Ramulator controller (memory-controllers MC-018,
// the pick pipeline MC-021).
//
// Not a policy: the shape of granite_core at 225094132 / 593fb5331 -- the
// bank-FIFO store under the bank-pick core (mc_bank_fifo_store + mc_cmd_arb_bank)
// -- as far as a cycle-approximate model can carry it. Every term below names
// the RTL term it stands for; the write-up lists the ones it does not carry.
//
//   * One command slot per MC cycle. The controller ticks at CK; the main slot
//     is every slot_ticks-th tick (2: DFI 1:2, the column on phase 0) and the
//     only command the other tick may carry is the row lane's (below). The
//     timing preset is the host's MC-cycle derivation in CK (DDR2 preset
//     DDR2_GRANITE_SKU100), so a constraint measured between two main-slot
//     commands rounds exactly as the RTL's MC-cycle counters do.
//   * The store: one FIFO per (direction, bank) inside a pool of
//     read_buffer_size / write_buffer_size entries (BANK_FIFO_DEPTH 0 = pool
//     admission only); a bank queue may not grow past bank_cap_mixed while the
//     other direction holds entries (BANK_CAP_MIXED, checked at every push as
//     the store does: the beats behind a refused one wait in order); one
//     entry = one BL4 column = one AXI beat. The admission is three registers
//     (MC-021 step 7): a pop frees its POOL slot to the host pool_gate_lag (2)
//     slots later and its bank-cap room cap_gate_lag (1) slot later, and an
//     accepted beat lands in its bank queue admit_lag (1) slot after (the pool
//     path is the 3 ISSUE-004 measured, the cap path 2); a write beat is a head
//     record wr_fill_lag (2) slots after it lands (its data fill and the
//     fill-done register; a read beat at once), and the request register is
//     the pipeline's below. The head of each queue is the pick's candidate.
//     peek_depth > 1 lets a bank whose head is a row conflict offer the oldest
//     row hit among its first peek_depth entries instead (MC-016's model of a
//     real lookahead; 1 = the shipped strict FIFO).
//   * THE PICK PIPELINE (mc_cmd_arb_bank's three stages, MC-021). Measured in the
//     proxy at 100 MHz (model_knob_grid_2026-11-17.md section 3): a command
//     the next-op hint did not pre-arm fires two MC cycles after its timer
//     opens, ACT -> ACT is t_rrd + 1, two slots go empty after a close-page
//     column pair, the hinted column lands at tRCD. None of that is a lag
//     term; it is the pipeline, so the model carries the pipeline:
//       - DECODE -> REQUEST REGISTER: each pair's head is classified (row hit
//         -> COL; open row + miss -> PRE, withheld while the OTHER direction's
//         head hits the row unless this direction owns the bus with its batch
//         not done, DIR_OWNS_ROWS; closed -> ACT) against the BANK's timer
//         with the lookahead pick_la (the request is raised when the timer
//         opens within pick_la slots, safe_*_la), and lands in a register the
//         select reads NEXT slot. The ACT after an auto-precharge: a head
//         that MISSES the closing row takes the decode's miss branch, whose
//         act lookahead carries the self-close extrapolation (mc_bank_timer
//         LA_AP, on for the bank-pick core) and is armed up to pick_la ahead
//         -- the SKU's drain close; a head that HITS the closing row (close
//         page, the next column of the same row) is classified as a column
//         and blocked until the row image closes, and its ACT is then
//         requested only once its timer is open -- the measured two-slot
//         hop (ap_act_la = true prices the RTL change that would arm it).
//         Rank-level terms (RD <-> WR turnaround, tRRD / tFAW, tCCD) are the
//         fire's (req_bank_timing; ISSUE-004). The row HIT is the head
//         record's flag, classified in the storage plane against the bank
//         timers' REGISTERED row image (one cycle stale by contract) and
//         registered into the record: a bank's heads are classified as hits
//         from hit_lag slots after its ACT (2), so the column request shows
//         at ACT + 3 where the hinted column fires at ACT + 2. Measured on
//         the proxy 72 / 72 (MC-021 step 4, 2026-11-19); the model had read
//         the hit live (ACT + 2), which let a column whose hint a hold had
//         discarded fire at ACT + 3 instead of the RTL's ACT + 5, and the
//         RTL's bank then missed its tRC slot in the four-bank rotation
//         (bank_interleave col_major_bl4: 389 against the board's 351 MB/s).
//       - SELECT -> WINNER REGISTER: from the request registers less the
//         self-stale mask (a pair whose picked / held / fired command cannot
//         be its next request -- a row command, or a column with no same-row
//         entry behind it -- is masked for the fire slot and the slot after;
//         a streaming column is never masked). A rotor from the pair past
//         the effective winner; after a row command columns first, after a
//         column row commands first (the alternation, `alternate`), a
//         rideable row (the lane's candidate set) counting as "after a row".
//         Within the columns: the next-op hint's column, the holding
//         direction's columns, the other direction's when xdir_ok (the holder
//         has no column pending and is not inside its idle hold, DIR_HOLD_IDLE,
//         or its batch is done, DIR_BATCH_MAX), then the hint, then rows;
//         within the rows the hint's row command, then the preferred
//         direction's row commands (the holder's until the batch is done),
//         then the hint, then columns. The winner register loads the HELD
//         winner (a valid, applicable winner whose bank timer opens within
//         pick_la and did not fire, w_hold_next; a column of the other
//         direction yields once the holder has a column pending), else the
//         short-hop SPECULATION on it (a hop shorter than the pipe, t <
//         pick_la, loads the same pair's next class), else the fresh pick.
//       - FIRE: the winner against the LIVE head (its class must still apply:
//         a stale pick costs the slot and is released) and the live timers;
//         an ACT's rank-level ok (tRRD / tFAW) is REGISTERED in
//         mc_global_timers, so the fire sees those two as they stood
//         rank_ok_lag slots earlier. A fire raises the next-op HINT for its
//         pair (ACT -> COL at tRCD, PRE -> ACT at tRP, a last-of-row column
//         without auto-precharge -> PRE at tWR / tRTP) when the hop's timer
//         is within pick_la: the hint is a request of its own class the
//         select reads next slot, so the hinted command fires the slot its
//         timer opens. The direction register (MC-017 form) follows a column
//         of the other direction, flips on "drained" or on the batch cap.
//   * The row lane (DUAL_ISSUE, MC-014): a second winner register, ROW
//     commands only, picked from the same request registers (a row request
//     on a bank with no column request, ACT before PRE, the rotor) and fired
//     beside a main-slot COLUMN fire only, never to the main winner's bank,
//     with the same registered rank ok; it holds while its class applies and
//     its bank opens within the pipe, and its pair is masked from the main
//     select while it holds with a column pending somewhere, the slot after
//     its load and the slot after its fire. It fires on the odd tick
//     (row_phase 1) but is TIMED AT ITS SLOT: the RTL's bank and rank
//     timers are MC-cycle counters that start at the fire's cycle whatever
//     its DFI phase, so a lane ACT in cycle n and a main ACT in cycle n + 2
//     are t_rrd apart to the RTL (3 CK on the wire, which the host's phase
//     margin allows for). The model therefore checks the lane's timing at
//     the slot tick and stamps the DRAM with the slot tick; timing it at the
//     odd tick cost the lane -> main ACT hop one CK, every third ACT under a
//     close-page interleave (bank_interleave col_major bl8: 333 against the
//     board's 387 MB/s; MC-021 step 3, 2026-11-19). lane: 0 off, 1 PRE
//     only, 2 ACT only, 3 either (the SKU).
//   * The auto-precharge SELF-CLOSE is the RTL's (ap_seq, memory-controllers MC-020 decision 2): the bank
//     timer fires it the MC cycle both its counters reach zero -- tRAS from the ACT, tRTP / tWR from the
//     column -- and reloads a tRP of its own for the next ACT (t_rp_ap_rd / t_rp_ap_wr, the TIMINGS_RP_AP
//     fields; -1 = the shared tRP, the RTL before the fields). The DRAM spec's RDA / WRA -> ACT terms stay
//     and the later of the two binds. Before this term the model took the CK-exact distance alone, which on
//     the phase-exact counters is one MC cycle short of the RTL's 5 + 2 on every close-page read chain.
//   * Auto-precharge (CLOSE_ON_DRAIN): a column closes its row when the entry
//     behind it in its bank queue is not the same row (the store's header
//     bit); page_close makes every column close (the board's close_page).
//     ap_stale = true masks an auto-precharging column's pair as a row
//     command's (the RTL question: the select skipping the stale column
//     class after a close-page column pair). ap_fire_stale (true, the RTL
//     since MC-021 step 4) masks the pair of a column that FIRED with
//     auto-precharge for the slot after its fire, as a row command's pair is;
//     false is the RTL before step 4, which masked only a fired pair whose
//     queue emptied, so the fired pair's leftover column request was live
//     again the cycle after and the rotor, starting past the fired pair,
//     handed it the select before the real column -- a wasted slot, and the
//     pair's fresh ACT request masked from the lane for a cycle (the four-bank
//     close-page rotation at 2.17 cycles per beat for 2.0).
//   * Refresh: the AllBank manager demands REFab every nREFI; while it is
//     pending nothing else fires (the demand block), the open rows close
//     (PREab, where the RTL drains per-bank PREs) and REFab follows; then
//     (rfc_block, MC-023 item 4) the pick core's tRFC counter, loaded the
//     slot after the grant, holds every demand request and fire until it
//     reads zero, so the first ACT fires at grant + 1 + tRFC + 2.
//     ref_drain_pb (MC-023 item 4, off by default) drains the RTL's way instead
//     of the PREab: one PREpb a slot off the registered row image, a lost slot
//     after each, the REF once the image shows every bank closed.
//   * The same-row ACT after a self-close (ap_row_lag, MC-023 item 1): a head
//     of the closed row decodes no ACT before fire + 2 (the row image clears
//     the slot after the fire, then the record re-classifies it): fire -> ACT 4.
//   * The entry behind a head (behind_lag, MC-023 item 4, off by default): the
//     store's behind_empty / behind_same_row count schedulable entries, one
//     slot after the landing; at 1, with ref_drain_pb, the hybrid's mixed cell
//     holds the RTL's modes (the post-refresh column the RTL leaves open).
//   * Not carried (the error bars): the pop shadow (the fire reads the live
//     head, which is the shadow's effect), the write-data fill and the sink /
//     return-ring back-pressure, the age overlay (HAS_AGE with age_thresh 0
//     is inert on the SKU), the hybrid page predictor of the board's
//     `defaults` (modelled as open_page), per-bank refresh PREs, the AXI
//     combiner, and the read-return / host path latency.
class GraniteSKUController : public ControllerBase {
  RAMULATOR_REGISTER_IMPLEMENTATION_DERIVED(IController, GraniteSKUController, ControllerBase, "GraniteSKU")

  // ---- knobs (the SKU's values are the defaults) ----
  int m_slot_ticks = 2;
  int m_bank_cap_mixed = 6;
  bool m_cap_per_beat = true;   // the cap on every beat (the store's push check w_rd_cap_ok / w_wr_cap_ok), not once per AXI burst
  int m_admit_lag = 1;          // MC cycles from a beat's ACCEPTANCE to its landing in its bank queue (the hold -> FIFO push). The gates the host
                                //   waits on are separate (MC-021 step 7, 2026-11-19): a pool slot a pop freed is offered pool_gate_lag slots after
                                //   the pop, bank-cap room cap_gate_lag slots after; measured on the proxy, pool path fire -> landing 3 (2 + 1), cap
                                //   path 2 (1 + 1), and the one slot between them is what let the model's reads take the bus back from a write
                                //   turn whose first ACT came one slot late (close_page mixed_bl8: the model held to the 255 cap, the RTL turns at 16)
  int m_behind_lag = 0;         // MC-023 item 4: slots after a beat LANDS before the head record sees it behind the head (behind_empty /
                                //   behind_same_row count only schedulable entries; the proxy, 2026-11-25: pushed at t, in r_rq_cnt at t + 1,
                                //   behind the head at t + 2, so one slot past the landing). 0 = seen the slot it lands (the model before)
  int m_pool_gate_lag = 2;      // slots after a pop before the freed pool slot is offered to the host (the pool valid clears two registers later)
  int m_cap_gate_lag = 1;       // slots after a pop before the bank queue count the cap reads shows it
  bool m_req_bank_timing = true;  // a request needs the BANK's timers only; rank-level terms gate the fire (the RTL decode)
  int m_pick_la = 2;            // LA: the decode's lookahead and the hint's reach, in slots (0 = every hop pays the pipe)
  int m_rank_ok_lag = 0;        // the ACT's rank-level ok seen this many slots late (1 = the N+1 global timers before memory-controllers BUG-004, 2026-11-18)
  bool m_ap_act_la = false;     // the lookahead reaches the ACT of a same-row head after an auto-precharge (measured: no; the RTL question)
  bool m_ap_stale = false;      // an auto-precharging column's pair is self-stale after its pick (the RTL question)
  int m_hit_lag = 2;            // slots after a bank's ACT before the decode sees its heads as row hits (registered row image -> record -> request; 1 = the hit read live)
  int m_close_lag = 2;          // slots after a PRE before a head that was HITTING the closed row requests its ACT: the record's hit flag is
                                //   classified against the bank timers' registered row image and registered, the same chain hit_lag counts on the
                                //   way up (proxy: PRE at t, the victim's column request still shown at t + 1, nothing at t + 2, its ACT request at
                                //   t + 3; the model had t + 2). On the open-page mixed cell the holder's PRE at a cap flip closes the waiting
                                //   direction's row, and that slot decides whether the waiter's own re-ACT or the holder's hinted re-ACT takes the
                                //   bank first (memory-controllers MC-021 item 3, 2026-11-19)
  int m_wr_fill_lag = 2;        // slots after a WRITE beat lands in its bank queue before it is a head record: the store's write record needs the
                                //   entry's data fill and the fill-done register (h.vld = has0 && r_wr_fdone), the read record only the queue
                                //   (measured: a beat entering an empty write queue is the pick's request 3 cycles after the queue count shows
                                //   it, a read beat 1; memory-controllers MC-021 step 6, 2026-11-19). It binds where a bank's queue runs empty
                                //   between bursts -- the close-page interleaved cells -- and sets the new bank's phase against the others'
  bool m_ap_fire_stale = true;  // the pair of a column that fired with auto-precharge is masked the slot after its fire (the RTL since MC-021 step 4; false = the RTL before, whose leftover column request won the select)
  bool m_ap_seq = true;         // the auto-precharge self-close as the RTL's bank timer sequences it: fire = max(ACT + tRAS, column + tRTP / tWR) in MC
                                //   cycles, the ACT at fire + t_rp_ap of the column's path (MC-020 decision 2; false = the CK-exact DRAM terms alone)
  int m_t_rp_ap_rd = -1;        // the tRP the self-close reloads after an RDA, MC cycles (TIMINGS_RP_AP.tRP_AP_RD); -1 = the shared tRP (the RTL before the field)
  int m_t_rp_ap_wr = -1;        // ... after a WRA (TIMINGS_RP_AP.tRP_AP_WR); -1 = the shared tRP
  bool m_rfc_block = true;      // the pick core's tRFC demand block (mc_cmd_arb_bank r_rfc_cnt / w_rfc_dmd_block): the
                                //   counter loads the CSR tRFC the cycle after the REF grant and blocks every demand
                                //   request and fire while non-zero, so the first ACT decodes at grant + 1 + tRFC and
                                //   fires two slots later (grant + 16 at the SKU's 13). false = the model before:
                                //   the ACT waits only for the device's tRFC, with the lookahead (grant + 13)
                                //   (memory-controllers MC-023 item 4, the proxy probe 2026-11-24)
  bool m_ref_drain_pb = false;  // MC-023 item 4: the refresh drain as mc_cmd_arb_bank's override does it -- one PREpb a slot, to the
                                //   lowest bank the REGISTERED row image (r_row_act, two slots behind the fires) shows open with its
                                //   registered pre-ready (r_pre_rdy, bank_pre_ready_la); the live gate refuses a bank the last slot's
                                //   PRE already closed, so that slot is lost; the REF only once the registered image shows every bank
                                //   closed. false = one PREab the slot every open bank can take it (the model before)
  size_t s_ref_pres = 0, s_ref_lost = 0;
  std::vector<bool> m_pre_rdy_reg;   // [bank] r_pre_rdy: the PRE lookahead-ready as it stood at the start of last slot
  std::vector<int> m_ref_img_reg;    // [bank] r_row_act: the open rows as they stood at the start of last slot (the fires of two slots back)
  int m_t_rfc_mc = 0;           // TIMINGS tRFC in MC cycles as the host derives it (a row -> row hop of nRFC)
  Clk_t m_rfc_free = 0;         // the first tick the tRFC counter reads zero
  int m_cmd_refab = -1;
  bool m_ap_close_rec = false;  // PROBE, kept for the record (MC-020 decision 2, 2026-11-22): the self-close through the record's hit
                                //   path -- the heads of the bank PRESENT when it fires take the close_lag path (as after a PRE), a head
                                //   landing later takes the lookahead. The proxy measured fire -> ACT 4 slots on three of four same-bank
                                //   close-page chains and exactly tRC on the fourth (the chain after the last column of each 4-column
                                //   AXI burst); this probe gives 4 on EVERY chain (87 MB/s against the proxy's 95 / 91 on close_page
                                //   col_major_bl4 with the field / the shared tRP), so what arms the fourth is not "it lands after the
                                //   close" and is not yet measured. The term waits for that measurement; false = the model as committed
                                //   2026-11-23 (ISSUE-005 / ISSUE-007 work): the fourth chain is the col_major walk's ROW STEP -- every
                                //   burst is a new row, so the head after a burst's last column is a miss from its first record. The
                                //   probe now gates only a head OF THE CLOSED ROW; with it on: close_page col_major_bl4 92 / 92 (board
                                //   92 / 95), row_thrash 349 / 352 (344 / 354), random 272 / 280 (270 / 283), bank_interleave
                                //   col_major_interleaved_bl4 355 / 358 (356 / 361) -- four cells the default over-prices by 10 .. 15 --
                                //   but close_page mixed_bl8 60 / 66 (board 73 / 121, the default's 73 / 117), so it stays off: the
                                //   mixed cell's same-row head is not present at the fire the way this probe sees it (MC-023)
  int m_ap_row_lag = 2;         // MC-023 item 1 (2026-11-25): a head OF THE ROW the self-close closed decodes no ACT request
                                //   before fire + ap_row_lag slots -- it reads as a hit until the row image clears the slot after
                                //   the fire, then the record re-classifies it -- so its ACT fires at fire + ap_row_lag + 2, the
                                //   proxy's fire + 4 (close_page incremental: ACT, RDA + 2, self-close at ACT + tRAS 5, next ACT
                                //   + 9 MC; the model had + 8, every close_page read side 10 .. 12.5 percent high). A head of
                                //   another row keeps the lookahead (the col_major chain across a burst's row step). Unlike the
                                //   ap_close_rec probe it leaves the lookahead off BEFORE the fire too. 0 = the model before
  int m_ap_close_lag = 0;       // PROBE, kept for the record: a flat gate from the fire on every head (1 overshoots the board, 2
                                //   undershoots; the mixture above is the term); 0 = off
  int m_dir_batch_max = 255;
  int m_dir_hold_idle = 8;
  // dir_mode 1: the read-priority direction register (memory-controllers MC-024, priced here before any RTL;
  //   char_results/model_mc024_read_priority_2026-11-24.md). A read hold has no batch cap. A write hold is capped
  //   at wr_burst columns. The register leaves the reads for the writes when the reads drain (as the symmetric
  //   register does) or on write STARVATION: a write head queued wr_starve slots with no write column fired
  //   (registered, as the RTL would carry it). 0 = the symmetric register, the RTL. Priced and NOT carried: a
  //   pool-occupancy watermark drain (the writers refill the pool as fast as it drains, so the drain ran to the
  //   cap and the reads starved: 289 MB/s), and a read quantum under write pressure (more turnarounds). The
  //   defaults 512 / 128 are the CSR reset (MC-024 decision 1): 140 MB/s of writes while reads hold the bus.
  int m_dir_mode = 0;
  int m_wr_starve = 512, m_wr_burst = 128;
  bool m_press = false;       // write starvation, registered
  int m_wr_wait = 0;          // slots a write head has been queued with no write column
  bool m_dir_owns_rows = true;
  int m_lane = 3;
  int m_lane_avoid_main = 0;    // PROBE (granite 2026-12-20): the lane's pick skips a bank the main lane owns, unless it is the only
                                //   lane candidate. 0 = the RTL (no exclusion; the clash term blocks the fire and the lane re-picks);
                                //   1 = the REGISTERED main winner's bank (r_win_pair, a flop); 2 = next slot's main winner (held,
                                //   speculated or freshly picked: the select's cone, the exclusion the sys100 build cut for timing)
  int m_lane_idle = 0;          // MC-020: 0 = the lane fires beside a main column only (the RTL); 1 = also into a main slot
                                //   with no command (the live idle-slot fire MC-014 cut); 2 = alone one slot after an idle
                                //   main slot (a registered idle), the main's row winner yielding that slot
  bool m_close_on_drain = true;
  bool m_alternate = true;
  bool m_page_close = false;
  bool m_ap_sibling_hold = false; // mc_cmd_arb_bank AP_SIBLING_HOLD (MC-034; granite 2026-12-19): a close-page auto-precharge
                                //   is withheld while a same-row entry is live behind the column (behind_same_row) or the
                                //   other direction's head hits the row (w_hit[pair ^ 1]); false = every close-page column closes
  // the page policy as the RTL has it (mc_page_policy; memory-controllers ISSUE-006, 2026-11-20)
  int m_page_mode = 4;          // PAGE_POLICY_CFG.policy_mode: 0 = the legacy flat rule (page_close, else close-on-drain: the
                                //   board's open_page preset, which writes mode 0), 1 static_open (never an auto-precharge),
                                //   2 static_close, 3 fixed_open (the timeout only), 4 hybrid -- the board's `defaults`, the RDL
                                //   reset: the drain auto-precharge on a known conflict (a different-row entry behind the
                                //   column) always, on a drained queue only where the bank's history arms it (drain_close_ok),
                                //   else the idle timeout closes the row
  int m_tr_init = 2;            // PAGE_TIMEOUT_CFG.tr_init: idle slots before the background close is requested (0 = off)
  int m_drain_arm_max_cols = 8; // DRAIN_ARM_MAX_COLS: a row that served at most this many columns before the bank moved on
                                //   is short-lived, and its successor may close on drain; a longer row is a stream
  bool m_pred_cmd_reg = true;   // PRED_CMD_REG: the policy's history sees the issued command one slot late (the bank-pick build)
  int m_peek_depth = 1;
  bool m_debug = false;      // print the slot state and the pick between debug_from and debug_to (CK)
  int m_debug_from = 0;
  int m_debug_to = 0;
  int m_stuck = 0;           // consecutive slots with queued requests and no command: the deadlock detector

  // ---- command ids and MC-cycle hop timers ----
  int m_cmd_act = -1, m_cmd_prepb = -1, m_cmd_prea = -1, m_cmd_rd = -1, m_cmd_wr = -1, m_cmd_rda = -1, m_cmd_wra = -1;
  int m_row_level = -1;
  int m_num_banks = 0;
  int m_t_rcd = 0, m_t_rp = 0, m_t_wr = 0, m_t_rtp = 0, m_t_ccd = 0;   // MC cycles (the host's derivation)
  int m_seq_t_ras = 0, m_seq_t_rtp = 0, m_seq_t_wr = 0;                // the bank timer's self-close counters (MC, on the SKU's phases; ap_seq)
  int m_nRRD = 0, m_nFAW = 0;                                          // CK (the registered rank view)
  int m_la_short = 0;                                                   // LA - 1: a hop this short is the speculation's

  // ---- op classes carried through the pipe ----
  enum Cls { CL_NONE = 0, CL_ACT = 1, CL_COL = 2, CL_PRE = 3 };
  struct Win { bool vld = false; int pair = 0; int cls = CL_NONE; };
  enum Src { SRC_NONE = 0, SRC_HINT, SRC_CDIR, SRC_COL, SRC_ROW };

  // ---- registers ----
  std::vector<bool> m_req;    // [pair] the request register (decoded last slot)
  std::vector<int> m_cls;     // [pair] its class
  std::vector<bool> m_stale;  // [pair] the self-stale mask this slot
  Win m_win;                  // the effective winner the fire stage serves
  Win m_lane_w;               // the row lane's winner
  Win m_hint;                 // the next-op hint (one slot)
  int m_rotor = 0;
  bool m_last_was_row = false;
  bool m_dir = false;         // false = reads hold the bus, true = writes
  int m_batch = 0;            // the holder's columns in this hold
  bool m_batch_done = false;  // registered compare on the next batch value, as the RTL
  bool m_dir_flip = false;    // the direction turned last slot (the leftover rule)
  int m_idle = 0;             // slots since the holder last fired
  bool m_col_more[2] = {false, false};   // a column of this direction fired last slot with a same-row entry behind
  std::vector<bool> m_bank_ap;           // [bank] closed by an auto-precharge (the un-armed ACT hop)
  std::vector<int> m_bank_ap_row;        // [bank] the row that auto-precharge closed
  std::vector<Clk_t> m_ap_ready_slot;    // [bank] the first slot an ACT may follow the bank's self-close (ap_seq: fire slot + t_rp_ap)
  std::vector<Clk_t> m_ap_fire_clk;      // [bank] the tick of the bank's self-close fire (ap_close_lag gates the ACT request from it)
  std::deque<Clk_t> m_act_clks;          // the last ACT issue slots (tRRD / tFAW as the registered ok sees them)
  std::vector<Clk_t> m_bank_act_clk;     // [bank] the slot of the bank's last ACT (the record's hit flag, hit_lag)
  std::vector<Clk_t> m_pair_closed_clk;  // [pair] the slot a PRE closed the row this pair's head was hitting (close_lag)
  // ---- the page policy's state (mc_page_policy) ----
  std::vector<int> m_bank_open_row;       // [bank] the open row, -1 closed (the policy's view of the registered row image)
  std::vector<AddrVec_t> m_bank_open_av;  // [bank] the opening ACT's address: the timeout PRE is issued on it
  std::vector<int> pp_last_row;           // [bank] the last row this bank really opened
  std::vector<bool> pp_last_vld, pp_to_closed, pp_keep_open, pp_drain_arm, pp_ap_closed;
  std::vector<int> pp_row_cols;           // [bank] columns the open row served (saturating)
  std::vector<bool> m_drain_ok;           // [bank] registered drain_close_ok: the drain auto-precharge may close this bank's row
  std::vector<int> pp_idle;               // [bank] the idle countdown
  std::vector<bool> pp_expired;           // [bank] sticky until the row closes
  bool m_to_req = false;                  // the registered background-close request ...
  int m_to_bank = 0;                      // ... and its bank (the lowest expired bank wins)
  std::vector<bool> m_ord;                // [bank] registered open_row_demand: a head of either direction hits the open row
  struct CmdEv { int cls = CL_NONE; int bank = -1; int row = -1; bool ap = false; bool to = false; };
  std::vector<CmdEv> m_slot_cmds;         // the commands issued this slot (main, timeout close, lane)
  std::vector<CmdEv> m_prev_cmds;         // ... and last slot's: the history's view with PRED_CMD_REG
  std::vector<int> m_row_img_prev;        // [bank] last slot's row image: the one the delayed command view is compared against
  // the lane's fire, waiting for the odd tick
  bool m_lane_pending = false;
  bool m_lane_alone_pending = false;   // lane_idle 2: the lane fires alone this slot
  int m_lane_cmd = -1;
  AddrVec_t m_lane_addr;

  // ---- per-slot work ----
  struct Head {
    bool vld = false;
    ReqBuffer::iterator it;
    ReqBuffer* buf = nullptr;
    int cmd = -1;
    bool is_col = false;
    bool behind_vld = false;
    bool behind_same_row = false;
  };
  std::vector<Head> m_heads;      // [2*bank + dir]
  std::vector<Head> m_oldest;     // the strict FIFO head (for the courtesy term when a peek substitutes)

  // ---- stats ----
  size_t s_slots = 0;
  size_t s_main_col = 0;
  size_t s_main_row = 0;
  size_t s_main_maint = 0;
  size_t s_lane_act = 0;
  size_t s_lane_pre = 0;
  size_t s_lane_dropped = 0;
  size_t s_lane_alone = 0;      // lane fires into an idle main slot (lane_idle)
  size_t s_lane_holds = 0;
  size_t s_ap_cols = 0;
  size_t s_ap_seq_holds = 0;  // main slots an ACT's DRAM terms were open and the sequenced self-close held it (ap_seq)
  size_t s_to_pre = 0;          // the background (timeout) closes issued
  size_t s_dir_flips = 0;
  size_t s_dir_flips_fire = 0;
  size_t s_dir_flips_drain = 0;
  size_t s_dir_flips_cap = 0;
  size_t s_zero_col_turns = 0;
  size_t s_rd_turns = 0;
  size_t s_wr_turns = 0;
  size_t s_cap_refused = 0;
  size_t s_win_holds = 0;     // main slots the winner held on a live timer (class applies, bank opens within the pipe)
  size_t s_rank_ok_holds = 0; // ... of which only the registered rank ok was closed
  size_t s_stale_picks = 0;   // main slots the winner's class no longer applied (a stale pick, released)
  size_t s_hint_picks = 0;    // winners loaded from the hint
  size_t s_spec_loads = 0;    // winners loaded from the short-hop speculation
  size_t s_empty_slots = 0;   // main slots with no winner at all
  size_t s_max_read_latency = 0;
  size_t s_max_write_wait = 0;
  size_t s_hold_slots[2] = {0, 0};   // main slots while reads / writes hold the register
  size_t s_cols[2] = {0, 0};         // read / write columns fired
  size_t s_rows[2] = {0, 0};         // read / write row commands fired from the main slot
  size_t s_xdir_cols = 0;            // columns of the non-holding direction (the register follows each one)

 public:
  void init() override {
    init_base();
    RAMULATOR_PARSE_PARAM(m_slot_ticks, int, "slot_ticks").default_val(2);
    RAMULATOR_PARSE_PARAM(m_bank_cap_mixed, int, "bank_cap_mixed").default_val(6);
    RAMULATOR_PARSE_PARAM(m_cap_per_beat, bool, "cap_per_beat").default_val(true);
    RAMULATOR_PARSE_PARAM(m_admit_lag, int, "admit_lag").default_val(1);
    RAMULATOR_PARSE_PARAM(m_behind_lag, int, "behind_lag").default_val(0);
    RAMULATOR_PARSE_PARAM(m_pool_gate_lag, int, "pool_gate_lag").default_val(2);
    RAMULATOR_PARSE_PARAM(m_cap_gate_lag, int, "cap_gate_lag").default_val(1);
    RAMULATOR_PARSE_PARAM(m_req_bank_timing, bool, "req_bank_timing").default_val(true);
    RAMULATOR_PARSE_PARAM(m_pick_la, int, "pick_la").default_val(2);
    RAMULATOR_PARSE_PARAM(m_rank_ok_lag, int, "rank_ok_lag").default_val(0);
    RAMULATOR_PARSE_PARAM(m_ap_act_la, bool, "ap_act_la").default_val(false);
    RAMULATOR_PARSE_PARAM(m_ap_stale, bool, "ap_stale").default_val(false);
    RAMULATOR_PARSE_PARAM(m_hit_lag, int, "hit_lag").default_val(2);
    RAMULATOR_PARSE_PARAM(m_wr_fill_lag, int, "wr_fill_lag").default_val(2);
    RAMULATOR_PARSE_PARAM(m_close_lag, int, "close_lag").default_val(2);
    RAMULATOR_PARSE_PARAM(m_ap_fire_stale, bool, "ap_fire_stale").default_val(true);
    RAMULATOR_PARSE_PARAM(m_ap_seq, bool, "ap_seq").default_val(true);
    RAMULATOR_PARSE_PARAM(m_t_rp_ap_rd, int, "t_rp_ap_rd").default_val(-1);
    RAMULATOR_PARSE_PARAM(m_t_rp_ap_wr, int, "t_rp_ap_wr").default_val(-1);
    RAMULATOR_PARSE_PARAM(m_ap_close_lag, int, "ap_close_lag").default_val(0);
    RAMULATOR_PARSE_PARAM(m_ap_row_lag, int, "ap_row_lag").default_val(2);
    RAMULATOR_PARSE_PARAM(m_ap_close_rec, bool, "ap_close_rec").default_val(false);
    RAMULATOR_PARSE_PARAM(m_rfc_block, bool, "rfc_block").default_val(true);
    RAMULATOR_PARSE_PARAM(m_ref_drain_pb, bool, "ref_drain_pb").default_val(false);
    RAMULATOR_PARSE_PARAM(m_dir_batch_max, int, "dir_batch_max").default_val(255);
    RAMULATOR_PARSE_PARAM(m_dir_hold_idle, int, "dir_hold_idle").default_val(8);
    RAMULATOR_PARSE_PARAM(m_dir_mode, int, "dir_mode").default_val(0);
    RAMULATOR_PARSE_PARAM(m_wr_starve, int, "wr_starve").default_val(512);
    RAMULATOR_PARSE_PARAM(m_wr_burst, int, "wr_burst").default_val(128);
    RAMULATOR_PARSE_PARAM(m_dir_owns_rows, bool, "dir_owns_rows").default_val(true);
    RAMULATOR_PARSE_PARAM(m_lane, int, "lane").default_val(3);
    RAMULATOR_PARSE_PARAM(m_lane_idle, int, "lane_idle").default_val(0);
    RAMULATOR_PARSE_PARAM(m_lane_avoid_main, int, "lane_avoid_main").default_val(0);
    RAMULATOR_PARSE_PARAM(m_close_on_drain, bool, "close_on_drain").default_val(true);
    RAMULATOR_PARSE_PARAM(m_alternate, bool, "alternate").default_val(true);
    RAMULATOR_PARSE_PARAM(m_page_close, bool, "page_close").default_val(false);
    RAMULATOR_PARSE_PARAM(m_ap_sibling_hold, bool, "ap_sibling_hold").default_val(false);
    RAMULATOR_PARSE_PARAM(m_page_mode, int, "page_mode").default_val(4);
    RAMULATOR_PARSE_PARAM(m_tr_init, int, "tr_init").default_val(2);
    RAMULATOR_PARSE_PARAM(m_drain_arm_max_cols, int, "drain_arm_max_cols").default_val(8);
    RAMULATOR_PARSE_PARAM(m_pred_cmd_reg, bool, "pred_cmd_reg").default_val(true);
    RAMULATOR_PARSE_PARAM(m_peek_depth, int, "peek_depth").default_val(1);
    RAMULATOR_PARSE_PARAM(m_debug, bool, "debug").default_val(false);
    RAMULATOR_PARSE_PARAM(m_debug_from, int, "debug_from").default_val(0);
    RAMULATOR_PARSE_PARAM(m_debug_to, int, "debug_to").default_val(0);
    if (m_slot_ticks < 1) throw std::runtime_error("GraniteSKU: slot_ticks must be >= 1");
    if (m_lane < 0 || m_lane > 3) throw std::runtime_error("GraniteSKU: lane must be 0..3");
    if (m_lane_idle < 0 || m_lane_idle > 2) throw std::runtime_error("GraniteSKU: lane_idle is 0..2");
    if (m_peek_depth < 1) throw std::runtime_error("GraniteSKU: peek_depth must be >= 1");
    if (m_page_mode < 0 || m_page_mode > 4) throw std::runtime_error("GraniteSKU: page_mode is 0..4");
    if (m_tr_init < 0 || m_tr_init > 255) throw std::runtime_error("GraniteSKU: tr_init is 0..255");
    if (m_dir_batch_max < 0 || m_dir_batch_max > 255) throw std::runtime_error("GraniteSKU: dir_batch_max is 0..255");
    if (m_admit_lag < 0) throw std::runtime_error("GraniteSKU: admit_lag must be >= 0");
    if (m_behind_lag < 0) throw std::runtime_error("GraniteSKU: behind_lag must be >= 0");
    if (m_pool_gate_lag < 0 || m_cap_gate_lag < 0) throw std::runtime_error("GraniteSKU: pool_gate_lag / cap_gate_lag must be >= 0");
    if (m_pick_la < 0) throw std::runtime_error("GraniteSKU: pick_la must be >= 0");
    if (m_rank_ok_lag < 0) throw std::runtime_error("GraniteSKU: rank_ok_lag must be >= 0");
    if (m_hit_lag < 0) throw std::runtime_error("GraniteSKU: hit_lag must be >= 0");
    if (m_wr_fill_lag < 0) throw std::runtime_error("GraniteSKU: wr_fill_lag must be >= 0");
    if (m_close_lag < 0) throw std::runtime_error("GraniteSKU: close_lag must be >= 0");
    if (m_ap_row_lag < 0) throw std::runtime_error("GraniteSKU: ap_row_lag must be >= 0");
    const auto& spec = *m_device.m_spec;
    m_cmd_act = spec.get_command_id("ACT");
    m_cmd_prepb = spec.get_command_id("PREpb");
    m_cmd_prea = spec.get_command_id("PREab");
    m_cmd_refab = spec.get_command_id("REFab");
    m_cmd_rd = spec.get_command_id("RD");
    m_cmd_wr = spec.get_command_id("WR");
    m_cmd_rda = spec.get_command_id("RDA");
    m_cmd_wra = spec.get_command_id("WRA");
    m_row_level = spec.get_level_id("Row");
    m_num_banks = static_cast<int>(m_device.m_bank_nodes.size());
    // the host's MC-cycle hop timers from the preset's CK values (ceil, as the host derives them)
    auto mc = [&](int ck) { return (ck + m_slot_ticks - 1) / m_slot_ticks; };
    const int nBL = spec.get_timing_value("nBL");
    m_t_rcd = mc(spec.get_timing_value("nRCD"));
    m_t_rp = mc(spec.get_timing_value("nRP"));
    m_t_wr = mc(spec.get_timing_value("nCWL") + nBL + spec.get_timing_value("nWR"));
    m_t_rtp = mc(nBL + spec.get_timing_value("nRTP") - 2);
    m_t_ccd = mc(spec.get_timing_value("nCCD"));
    // the bank timer's self-close counters (ap_seq), as the host derives them on the SKU's fixed phases: columns on
    // phase 0, row commands on row_phase (1 with the lane on, 0 without), so a column -> row-phase hop of n CK is
    // ceil((n - row) / slot) MC cycles and a row -> row hop ceil(n / slot). m_t_wr / m_t_rtp above keep the plain
    // slot rounding the hint timers were measured with (MC-021); at the SKU's point only tWR differs (3 against 4)
    const int row_ck = (m_lane != 0 && m_slot_ticks >= 2) ? 1 : 0;
    auto hop = [&](int n_ck, int d_ck) { return std::max(1, (std::max(0, n_ck - d_ck) + m_slot_ticks - 1) / m_slot_ticks); };
    m_seq_t_ras = hop(spec.get_timing_value("nRAS"), 0);
    m_seq_t_rtp = hop(nBL + spec.get_timing_value("nRTP") - 2, row_ck);
    m_seq_t_wr = hop(spec.get_timing_value("nCWL") + nBL + spec.get_timing_value("nWR"), row_ck);
    m_t_rfc_mc = hop(spec.get_timing_value("nRFC"), 0);
    if (m_t_rp_ap_rd < 0) m_t_rp_ap_rd = m_t_rp;
    if (m_t_rp_ap_wr < 0) m_t_rp_ap_wr = m_t_rp;
    m_nRRD = spec.get_timing_value("nRRD");
    m_nFAW = spec.get_timing_value("nFAW");
    m_la_short = m_pick_la > 0 ? m_pick_la - 1 : 0;
    const int np = 2 * m_num_banks;
    m_heads.assign(np, Head{});
    m_oldest.assign(np, Head{});
    m_req.assign(np, false);
    m_cls.assign(np, CL_NONE);
    m_stale.assign(np, false);
    m_bank_ap.assign(m_num_banks, false);
    m_bank_ap_row.assign(m_num_banks, -1);
    m_ap_ready_slot.assign(m_num_banks, static_cast<Clk_t>(-(1 << 30)));
    m_ap_fire_clk.assign(m_num_banks, static_cast<Clk_t>(-(1 << 30)));
    m_bank_act_clk.assign(m_num_banks, static_cast<Clk_t>(-(1 << 30)));
    m_pair_closed_clk.assign(2 * m_num_banks, static_cast<Clk_t>(-(1 << 30)));
    m_bank_open_row.assign(m_num_banks, -1);
    m_bank_open_av.assign(m_num_banks, AddrVec_t{});
    pp_last_row.assign(m_num_banks, -1);
    pp_last_vld.assign(m_num_banks, false);
    pp_to_closed.assign(m_num_banks, false);
    pp_keep_open.assign(m_num_banks, false);
    pp_drain_arm.assign(m_num_banks, false);
    pp_ap_closed.assign(m_num_banks, false);
    pp_row_cols.assign(m_num_banks, 0);
    m_drain_ok.assign(m_num_banks, false);
    pp_idle.assign(m_num_banks, 0);
    pp_expired.assign(m_num_banks, false);
    m_ord.assign(m_num_banks, false);
    m_row_img_prev.assign(m_num_banks, -1);
    m_pre_rdy_reg.assign(m_num_banks, false);
    m_ref_img_reg.assign(m_num_banks, -1);
  }

  void setup(IFrontEnd* frontend, IMemorySystem* memory_system) override {
    setup_base(frontend, memory_system);
    m_stats.add("sku_slots", s_slots);
    m_stats.add("sku_main_col", s_main_col);
    m_stats.add("sku_main_row", s_main_row);
    m_stats.add("sku_main_maint", s_main_maint);
    m_stats.add("sku_lane_act", s_lane_act);
    m_stats.add("sku_lane_pre", s_lane_pre);
    m_stats.add("sku_lane_dropped", s_lane_dropped);
    m_stats.add("sku_lane_alone", s_lane_alone);
    m_stats.add("sku_lane_holds", s_lane_holds);
    m_stats.add("sku_ap_cols", s_ap_cols);
    m_stats.add("sku_ap_seq_holds", s_ap_seq_holds);
    m_stats.add("sku_to_pre", s_to_pre);
    m_stats.add("sku_ref_pres", s_ref_pres);
    m_stats.add("sku_ref_lost", s_ref_lost);
    m_stats.add("sku_dir_flips", s_dir_flips);
    m_stats.add("sku_dir_flips_fire", s_dir_flips_fire);
    m_stats.add("sku_dir_flips_drain", s_dir_flips_drain);
    m_stats.add("sku_dir_flips_cap", s_dir_flips_cap);
    m_stats.add("sku_zero_col_turns", s_zero_col_turns);
    m_stats.add("sku_rd_turns", s_rd_turns);
    m_stats.add("sku_wr_turns", s_wr_turns);
    m_stats.add("sku_cap_refused", s_cap_refused);
    m_stats.add("sku_win_holds", s_win_holds);
    m_stats.add("sku_rank_ok_holds", s_rank_ok_holds);
    m_stats.add("sku_stale_picks", s_stale_picks);
    m_stats.add("sku_hint_picks", s_hint_picks);
    m_stats.add("sku_spec_loads", s_spec_loads);
    m_stats.add("sku_empty_slots", s_empty_slots);
    m_stats.add("sku_max_read_latency", s_max_read_latency);
    m_stats.add("sku_max_write_wait", s_max_write_wait);
    m_stats.add("sku_rd_hold_slots", s_hold_slots[0]);
    m_stats.add("sku_wr_hold_slots", s_hold_slots[1]);
    m_stats.add("sku_rd_cols", s_cols[0]);
    m_stats.add("sku_wr_cols", s_cols[1]);
    m_stats.add("sku_rd_rows", s_rows[0]);
    m_stats.add("sku_wr_rows", s_rows[1]);
    m_stats.add("sku_xdir_cols", s_xdir_cols);
  }

  // Admission (the AXI intakes): the request lands in its direction's pool if there is room, and --
  // BANK_CAP_MIXED -- not while its bank queue already holds bank_cap_mixed entries with the other
  // direction holding any. The RTL applies that cap when it takes the AW / AR, i.e. once per AXI
  // BURST, and the burst's remaining beats then enter as the pool has room; the trace carries beats,
  // so a beat contiguous with the last one admitted in its direction (the same burst) is exempt and
  // the cap falls on the first beat of a new burst. No write coalescing and no read forwarding: the
  // board does neither (the controller this inherits from does both, and a wrapped walk trips them),
  // so this is the base's send without those two paths.
  Addr_t m_last_admitted[2] = {-1, -1};
  // Accepted beats on their way into their bank queue (the hold -> FIFO push, admit_lag MC cycles;
  // the gates the host waited on are the pop log's, see pops_hidden): they hold their pool slot and count for the bank cap from the
  // acceptance, and the decode sees them admit_lag slots later (memory-controllers ISSUE-004: with no
  // lag the holder's next burst on a shared bank is always present at its auto-precharge and wins the
  // bank's ACT; the RTL's arrives cycles after the pop and the waiting direction's ACT rides instead).
  struct Staged { Clk_t ready; Request req; };
  std::deque<Staged> m_staged[2];
  // pops the host has not seen yet: (clk of the pop, bank). A pop at clk t is invisible to the pool gate until
  // t + pool_gate_lag slots and to the bank cap until t + cap_gate_lag slots (the RTL's registered counts).
  std::deque<std::pair<Clk_t, int>> m_pops[2];
  int pops_hidden(int d, int lag_slots, int bank = -1) const {
    int n = 0;
    for (const auto& pc : m_pops[d]) {
      if (m_clk < pc.first + static_cast<Clk_t>(lag_slots) * m_slot_ticks && (bank < 0 || pc.second == bank)) n++;
    }
    return n;
  }
  void prune_pops() {
    const Clk_t keep = static_cast<Clk_t>(std::max(m_pool_gate_lag, m_cap_gate_lag)) * m_slot_ticks;
    for (int d = 0; d < 2; d++) {
      while (!m_pops[d].empty() && m_clk >= m_pops[d].front().first + keep) m_pops[d].pop_front();
    }
  }

  bool send(Request& req) override {
    if (req.type_id != Request::Type::Read && req.type_id != Request::Type::Write) {
      throw std::runtime_error("GraniteSKU only accepts Read (0) and Write (1) requests");
    }
    m_addr_mapper->apply(req);
    req.addr_vec[0] = m_channel_id;
    req.final_command = m_device.m_spec->supported_requests[req.type_id];
    const bool is_wr = req.type_id == Request::Type::Write;
    ReqBuffer& own = is_wr ? m_write_buffer : m_read_buffer;
    ReqBuffer& other = is_wr ? m_read_buffer : m_write_buffer;
    const int d = is_wr ? 1 : 0;
    const bool continues_burst = m_last_admitted[d] >= 0 && req.addr == m_last_admitted[d] + m_device.m_spec->get_tx_bytes();
    const int od = 1 - d;
    const size_t other_held = other.size() + m_staged[od].size();
    if (m_bank_cap_mixed > 0 && other_held > 0 && (m_cap_per_beat || !continues_burst)) {
      const int bank = m_device.get_flat_bank_id(req.addr_vec);
      int n = 0;
      for (auto& r : own.buffer) {
        if (m_device.get_flat_bank_id(r.addr_vec) == bank) n++;
      }
      for (auto& st : m_staged[d]) {
        if (m_device.get_flat_bank_id(st.req.addr_vec) == bank) n++;
      }
      n += pops_hidden(d, m_cap_gate_lag, bank);
      if (n >= m_bank_cap_mixed) {
        s_cap_refused++;
        return false;
      }
    }
    if (own.size() + m_staged[d].size() + static_cast<size_t>(pops_hidden(d, m_pool_gate_lag)) >= own.max_size) {
      return false;
    }
    req.arrive = m_clk;
    req.id = m_next_req_id;
    if (m_admit_lag > 0) {
      m_staged[d].push_back({m_clk + static_cast<Clk_t>(m_admit_lag) * m_slot_ticks, req});
    } else if (!own.enqueue(req)) {
      req.arrive = -1;
      return false;
    }
    m_next_req_id++;
    m_last_admitted[d] = req.addr;
    if (dbg()) std::cout << "[sku] clk " << m_clk << " admit " << (is_wr ? "wr" : "rd") << " bank " << m_device.get_flat_bank_id(req.addr_vec)
                         << " row " << req.addr_vec[m_row_level] << (m_admit_lag > 0 ? " staged" : "") << std::endl;
    if (is_wr) s_num_write_reqs++; else s_num_read_reqs++;
    return true;
  }

  void tick() override {
    tick_prologue();
    m_refresh->tick();
    const bool main_slot = (m_clk % m_slot_ticks) == 0;
    if (!main_slot) {
      fire_lane();
      return;
    }
    m_lane_pending = false;
    s_slots++;
    prune_pops();
    for (int d = 0; d < 2; d++) {
      ReqBuffer& buf = d ? m_write_buffer : m_read_buffer;
      while (!m_staged[d].empty() && m_staged[d].front().ready <= m_clk) {
        if (!buf.enqueue(m_staged[d].front().req)) {
          throw std::runtime_error("GraniteSKU: a staged beat found no pool slot (the admission reserved one)");
        }
        m_staged[d].pop_front();
      }
    }
    if (dbg()) {
      std::cout << "[sku] clk " << m_clk << " dir " << m_dir << " batch " << m_batch << " idle " << m_idle
                << " rd " << m_read_buffer.size() << " wr " << m_write_buffer.size()
                << " prio " << m_priority_buffer.size() << " pending " << m_pending.size() << std::endl;
    }
    // r_pre_rdy for next slot: bank_pre_ready_la as it stands now, before this slot's commands
    std::vector<bool> pre_rdy_now(m_num_banks, false);
    const std::vector<int> img_now = m_bank_open_row;
    if (m_ref_drain_pb) {
      for (int b = 0; b < m_num_banks; b++)
        pre_rdy_now[b] = m_bank_open_row[b] >= 0 && !(m_ap_seq && m_bank_ap[b]) &&
                         m_device.m_bank_nodes[b]->check_timing(m_cmd_prepb, m_bank_open_av[b],
                                                                m_clk + static_cast<Clk_t>(m_pick_la) * m_slot_ticks);
    }
    // refresh demanded: drain (PREab) then grant; the demand block holds every demand fire this slot
    bool fire_allowed = true;
    const bool ref_pending = m_priority_buffer.size() > 0;
    if (ref_pending && m_ref_drain_pb) {
      // the override's drain scan reads the registered row image (r_row_act: the open rows at the start of last slot,
      // so a PRE fired last slot still shows open) and the registered pre-ready (r_pre_rdy, taken at the same point)
      bool img_open = false;
      int j = -1;
      for (int b = 0; b < m_num_banks; b++) {
        // a bank whose self-close is still pending keeps r_row_valid until it fires (mc_bank_timer), and the
        // registered image clears two slots after: open to the scan, but never pre-ready (safe_pre_la is
        // !r_ap_pending), so it holds the REF without taking a PRE
        const bool ap_open = m_ap_seq && m_bank_ap[b] && m_clk < m_ap_fire_clk[b] + static_cast<Clk_t>(2 * m_slot_ticks);
        if (ap_open) { img_open = true; continue; }
        if (m_ref_img_reg[b] < 0) continue;
        img_open = true;
        if (j < 0 && m_pre_rdy_reg[b]) j = b;
      }
      if (img_open) {
        if (j >= 0 && m_bank_open_row[j] >= 0 && check_timing(m_cmd_prepb, m_bank_open_av[j])) {
          m_device.issue_command(m_cmd_prepb, m_bank_open_av[j], m_clk);
          note_close(j);
          m_bank_open_row[j] = -1;
          m_slot_cmds.push_back(CmdEv{CL_PRE, j, -1, false, false});
          s_ref_pres++;
          s_main_maint++;
          if (dbg()) std::cout << "[sku] clk " << m_clk << " refresh drain PRE bank " << j << std::endl;
        } else {
          s_ref_lost++;
        }
      } else {
        Candidate cand = pick_priority_if();
        if (cand.valid && cand.it->command == m_cmd_refab) {
          m_rfc_free = m_clk + static_cast<Clk_t>(1 + m_t_rfc_mc) * m_slot_ticks;
          issue(cand.it, *cand.buffer);
          s_main_maint++;
          if (dbg()) std::cout << "[sku] clk " << m_clk << " maint cmd " << cand.it->command << std::endl;
        }
      }
      fire_allowed = false;
    } else if (ref_pending) {
      Candidate cand = pick_priority_if();
      if (cand.valid) {
        if (cand.it->command == m_cmd_prea) {
          for (int b = 0; b < m_num_banks; b++) if (m_bank_open_row[b] >= 0) {
            m_bank_open_row[b] = -1;
            m_slot_cmds.push_back(CmdEv{CL_PRE, b, -1, false, false});
          }
        }
        if (cand.it->command == m_cmd_refab)
          m_rfc_free = m_clk + static_cast<Clk_t>(1 + m_t_rfc_mc) * m_slot_ticks;
        issue(cand.it, *cand.buffer);
        s_main_maint++;
        if (dbg()) std::cout << "[sku] clk " << m_clk << " maint cmd " << cand.it->command << std::endl;
      }
      fire_allowed = false;
    }
    if (m_rfc_block && m_clk < m_rfc_free) fire_allowed = false;
    schedule_slot(fire_allowed, ref_pending);
    if (m_ref_drain_pb) { m_pre_rdy_reg = pre_rdy_now; m_ref_img_reg = img_now; }
  }

 private:
  bool dbg() const { return m_debug && m_clk >= m_debug_from && m_clk < m_debug_to; }
  static int pair_of(int bank, bool dir) { return 2 * bank + (dir ? 1 : 0); }
  static bool dir_of(int pair) { return (pair & 1) != 0; }
  static int bank_of(int pair) { return pair >> 1; }
  static const char* cls_name(int c) { return c == CL_ACT ? "ACT" : c == CL_COL ? "COL" : c == CL_PRE ? "PRE" : "-"; }

  int row_of(const Request& r) const { return r.addr_vec[m_row_level]; }
  int cls_of_cmd(int cmd) const {
    if (cmd == m_cmd_act) return CL_ACT;
    if (cmd == m_cmd_prepb) return CL_PRE;
    return CL_COL;
  }

  // ---- the store's view: one head per (direction, bank) ----
  void build_heads() {
    std::fill(m_heads.begin(), m_heads.end(), Head{});
    std::fill(m_oldest.begin(), m_oldest.end(), Head{});
    const auto& meta = m_device.m_spec->command_meta;
    for (int d = 0; d < 2; d++) {
      ReqBuffer& buf = d ? m_write_buffer : m_read_buffer;
      // pass 1: the strict FIFO head and the entry behind it, in arrival order
      std::vector<int> depth(m_num_banks, 0);
      std::vector<bool> unfilled(m_num_banks, false);
      for (auto it = buf.begin(); it != buf.end(); ++it) {
        const int bank = m_device.get_flat_bank_id(it->addr_vec);
        const int p = pair_of(bank, d);
        Head& h = m_oldest[p];
        if (unfilled[bank]) continue;
        if (!h.vld) {
          // a write beat is a head record only once its data fill and the fill-done register are behind it
          // (wr_fill_lag slots after it lands); until then its pair has no head -- the queue is in order
          if (d == 1 && m_wr_fill_lag > 0 &&
              m_clk < it->arrive + static_cast<Clk_t>(m_admit_lag + m_wr_fill_lag) * m_slot_ticks) {
            unfilled[bank] = true;
            continue;
          }
          h.vld = true;
          h.it = it;
          h.buf = &buf;
        } else if (depth[bank] == 1) {
          // the entry behind counts once it is schedulable (behind_lag slots after it lands); a later one landed later
          const Clk_t seen = it->arrive + static_cast<Clk_t>(m_admit_lag + m_behind_lag) * m_slot_ticks;
          if (m_behind_lag == 0 || m_clk >= seen) {
            h.behind_vld = true;
            h.behind_same_row = row_of(*it) == row_of(*h.it);
          }
        }
        depth[bank]++;
      }
      for (int bank = 0; bank < m_num_banks; bank++) {
        const int p = pair_of(bank, d);
        Head& h = m_oldest[p];
        if (!h.vld) continue;
        h.cmd = get_preq_command(h.it->final_command, h.it->addr_vec);
        h.is_col = meta[h.cmd].is_accessing;
        m_heads[p] = h;
      }
      // pass 2 (peek_depth > 1): a bank whose head is a row conflict offers the
      // oldest row hit among its first peek_depth entries, if no older entry in
      // that window carries the same address.
      if (m_peek_depth > 1) {
        std::vector<int> seen(m_num_banks, 0);
        std::vector<bool> done(m_num_banks, false);
        for (auto it = buf.begin(); it != buf.end(); ++it) {
          const int bank = m_device.get_flat_bank_id(it->addr_vec);
          const int p = pair_of(bank, d);
          seen[bank]++;
          if (seen[bank] == 1 || seen[bank] > m_peek_depth || done[bank]) continue;
          Head& head = m_heads[p];
          if (!meta[head.cmd].is_closing) {
            done[bank] = true;  // a hit, or an ACT on a closed bank: nothing behind it is a hit
            continue;
          }
          const int c = get_preq_command(it->final_command, it->addr_vec);
          if (!meta[c].is_accessing) continue;
          bool blocked = false;
          int k = 0;
          for (auto jt = buf.begin(); jt != it && k < m_peek_depth; ++jt) {
            if (m_device.get_flat_bank_id(jt->addr_vec) != bank) continue;
            k++;
            if (jt->addr == it->addr) { blocked = true; break; }
          }
          if (blocked) continue;
          Head sub = head;
          sub.it = it;
          sub.cmd = c;
          sub.is_col = true;
          sub.behind_vld = true;
          sub.behind_same_row = false;
          m_heads[p] = sub;
          done[bank] = true;
        }
      }
    }
  }

  // ---- timers ----
  // the bank node's own timers (the RTL's per-bank bank_*_ready); rank / channel terms are the fire's
  bool bank_ready_at(int cmd, const AddrVec_t& av, Clk_t clk) {
    return m_device.m_bank_nodes[m_device.get_flat_bank_id(av)]->check_timing(cmd, av, clk) && ap_seq_ok(cmd, av, clk);
  }
  // ap_seq: an ACT into a bank the self-close closed waits for the sequenced counters (bank_ready_at, the fire, the
  // lane); the slot is the RTL's MC cycle, the lane's odd tick included
  Clk_t slot_of(Clk_t clk) const { return clk / m_slot_ticks; }
  bool ap_seq_ok(int cmd, const AddrVec_t& av, Clk_t clk) const {
    if (!m_ap_seq || cmd != m_cmd_act) return true;
    return slot_of(clk) >= m_ap_ready_slot[m_device.get_flat_bank_id(av)];
  }
  // the decode's timer: the bank's (or every timer, req_bank_timing off), open within `la` slots
  bool decode_timer(int cmd, const AddrVec_t& av, int la) {
    const Clk_t at = m_clk + static_cast<Clk_t>(la) * m_slot_ticks;
    return m_req_bank_timing ? bank_ready_at(cmd, av, at) : (m_device.check_timing(cmd, av, at) && ap_seq_ok(cmd, av, at));
  }
  // the lookahead the hold reads (bank_*_ready_la): the bank opens within the pipe depth
  bool bank_la_ok(int cmd, const AddrVec_t& av) { return bank_ready_at(cmd, av, m_clk + static_cast<Clk_t>(m_pick_la) * m_slot_ticks); }
  // the registered rank ok for an ACT (mc_global_timers): tRRD / tFAW as they stood rank_ok_lag slots before this slot
  bool rank_ok_registered() const {
    if (m_rank_ok_lag == 0 || m_act_clks.empty()) return true;
    const Clk_t at = m_clk - static_cast<Clk_t>(m_rank_ok_lag) * m_slot_ticks;
    if (m_act_clks.back() + m_nRRD > at) return false;
    if (m_act_clks.size() >= 4 && m_act_clks[m_act_clks.size() - 4] + m_nFAW > at) return false;
    return true;
  }
  void note_act(Clk_t slot) {
    m_act_clks.push_back(slot);
    while (m_act_clks.size() > 4) m_act_clks.pop_front();
  }
  // the record's hit flag: a bank's heads read as row hits from hit_lag slots after its ACT (the bank timers'
  // registered row image, one cycle stale, registered into the head record; the request register is the decode's)
  // a PRE on the bank: every pair of it whose head reads as a column was hitting the row it closes
  void note_close(int bank) {
    for (int d = 0; d < 2; d++) {
      const int p = pair_of(bank, d);
      if (m_heads[p].vld && m_heads[p].is_col) m_pair_closed_clk[p] = m_clk;
    }
  }
  bool hit_visible(int bank) const {
    return m_clk - m_bank_act_clk[bank] >= static_cast<Clk_t>(m_hit_lag) * m_slot_ticks;
  }

  // round robin from the pair after `from`: the lowest set bit at or above it, else the lowest
  int rr_pick(const std::vector<bool>& set, int from) const {
    const int np = 2 * m_num_banks;
    for (int p = from; p < np; p++) if (set[p]) return p;
    for (int p = 0; p < from; p++) if (set[p]) return p;
    return -1;
  }
  static bool any_of(const std::vector<bool>& v) {
    for (bool b : v) if (b) return true;
    return false;
  }

  // ---- DECODE: next slot's request registers, from this slot's heads and timers ----
  void decode(bool ref_pending, std::vector<bool>& req_nxt, std::vector<int>& cls_nxt) {
    const int np = 2 * m_num_banks;
    for (int p = 0; p < np; p++) {
      req_nxt[p] = false;
      cls_nxt[p] = CL_NONE;
      const Head& h = m_heads[p];
      if (!h.vld) continue;
      if (m_rfc_block && m_clk < m_rfc_free) continue;   // the tRFC demand block holds the request registers clear
      const bool d = dir_of(p);
      if (h.is_col) {
        // a hit the record does not show yet is no request at all (the ACT's hinted column fires without one)
        if (hit_visible(bank_of(p)) && decode_timer(h.cmd, h.it->addr_vec, m_pick_la)) { req_nxt[p] = true; cls_nxt[p] = CL_COL; }
      } else if (h.cmd == m_cmd_prepb) {
        // the PRE courtesy: the other direction's head hitting the open row holds the close,
        // unless this direction owns the bus and its batch is not done
        const Head& o = m_oldest[p ^ 1];
        const bool other_hit = o.vld && o.is_col;
        const bool courtesy = !other_hit || (m_dir_owns_rows && d == m_dir && !m_batch_done);
        if (courtesy && decode_timer(h.cmd, h.it->addr_vec, m_pick_la)) { req_nxt[p] = true; cls_nxt[p] = CL_PRE; }
      } else if (h.cmd == m_cmd_act) {
        if (ref_pending) continue;
        // a head whose row a PRE just closed still reads as a hit in the record for close_lag slots (its column
        // request cannot fire), and its ACT request follows the record
        if (m_clk - m_pair_closed_clk[p] < static_cast<Clk_t>(m_close_lag) * m_slot_ticks) continue;
        // the ACT after an auto-precharge: the bank's heads read the row as open until the self-close fires and the
        // row image clears the cycle after; the record and the request register follow (ap_close_lag, measured:
        // fire -> ACT 4 slots), so no ACT request before fire + ap_close_lag -- and then armed for a head that
        // misses the closed row (the decode's miss branch, LA_AP), requested at the timer for a head of the same
        // row (measured), unless ap_act_la
        const int b = bank_of(p);
        // (ap_close_lag 0 is OFF: until 2026-11-23 this compared m_clk - fire < 0, true while the self-close was still
        // pending, so an ACT request lost its lookahead across every pending self-close -- the bank_interleave bl4
        // read chain ran 7 MC for tRC 6, 446 for the board's 516; memory-controllers MC-023 item 2)
        if (m_ap_seq && m_ap_close_lag > 0 &&
            m_clk - m_ap_fire_clk[b] < static_cast<Clk_t>(m_ap_close_lag) * m_slot_ticks) continue;
        // the same_row rule (no lookahead for a head of the row the self-close closed) is the model before ap_close_rec
        const bool same_row = m_bank_ap[b] && m_bank_ap_row[b] == row_of(*h.it);
        if (m_ap_seq && same_row && m_ap_row_lag > 0 &&
            m_clk < m_ap_fire_clk[b] + static_cast<Clk_t>(m_ap_row_lag) * m_slot_ticks) continue;
        const int la = (same_row && !m_ap_act_la && !(m_ap_seq && m_ap_close_rec)) ? 0 : m_pick_la;
        if (decode_timer(h.cmd, h.it->addr_vec, la)) { req_nxt[p] = true; cls_nxt[p] = CL_ACT; }
      }
    }
  }

  void schedule_slot(bool fire_allowed, bool ref_pending) {
    const int np = 2 * m_num_banks;
    const std::vector<int> row_at_start = m_bank_open_row;   // the registered row image the policy reads this slot
    build_heads();
    // ap_close_rec: a bank whose self-close fires this slot closes the row under every head it has NOW -- they read it
    // as open until the row image clears next slot and their ACT requests follow the record (close_lag from here), as
    // after a PRE; a head landing later is a miss from its first record and the lookahead arms it
    if (m_ap_seq && m_ap_close_rec) {
      for (int b = 0; b < m_num_banks; b++) {
        if (m_ap_fire_clk[b] != m_clk) continue;
        for (int d = 0; d < 2; d++) {
          const int p = pair_of(b, d);
          // only a head of the row the self-close closed read it as open; a head of another row was a miss from
          // its first record and the lookahead arms its ACT (the col_major chains across a burst's row step)
          if (m_heads[p].vld && row_of(*m_heads[p].it) == m_bank_ap_row[b]) m_pair_closed_clk[p] = m_clk;
        }
      }
    }
    std::vector<bool> ord_now(m_num_banks, false);            // a head of either direction hits its bank's open row
    for (int p = 0; p < np; p++) if (m_heads[p].vld && m_heads[p].is_col) ord_now[bank_of(p)] = true;
    std::vector<bool> req_nxt(np, false);
    std::vector<int> cls_nxt(np, CL_NONE);
    decode(ref_pending, req_nxt, cls_nxt);

    // ---- the registered request sets the select reads ----
    std::vector<bool> req_ok(np, false), req_col(np, false), req_col_dir(np, false), req_row(np, false);
    bool col_pend[2] = {m_col_more[0], m_col_more[1]}, col_any[2] = {false, false}, row_any[2] = {false, false};
    bool oth_req_any = false;
    const int cur = m_dir ? 1 : 0;
    for (int p = 0; p < np; p++) {
      const int d = dir_of(p) ? 1 : 0;
      const bool is_col = m_cls[p] == CL_COL;
      req_ok[p] = m_req[p] && !m_stale[p];
      req_col[p] = req_ok[p] && is_col;
      req_col_dir[p] = req_col[p] && d == cur;
      req_row[p] = req_ok[p] && !is_col;
      if (m_req[p] && is_col) col_pend[d] = true;        // pending: registered, the stale mask not applied
      if (req_col[p]) col_any[d] = true;
      if (req_row[p]) row_any[d] = true;
      if (m_req[p] && d != cur) oth_req_any = true;
    }
    bool cur_queued = false;
    for (int p = 0; p < np; p++) if (m_heads[p].vld && (dir_of(p) ? 1 : 0) == cur) cur_queued = true;
    const bool hold_idle = m_dir_hold_idle > 0 && cur_queued && m_idle < m_dir_hold_idle;
    const bool xdir_ok = !(col_pend[cur] || hold_idle) || m_batch_done;
    // the row preference: the holder's row commands until the batch is done, then the other's; the test
    // reads the registered requests (an empty preferred class falls through to any row request)
    const int pref_dir = m_batch_done ? 1 - cur : cur;
    bool row_pref_any = false;
    for (int p = 0; p < np; p++) if (m_req[p] && m_cls[p] != CL_COL && (dir_of(p) ? 1 : 0) == pref_dir) row_pref_any = true;
    std::vector<bool> req_row_pref(np, false);
    for (int p = 0; p < np; p++) req_row_pref[p] = req_row[p] && (!row_pref_any || (dir_of(p) ? 1 : 0) == pref_dir);
    // the lane's candidate set: row requests on banks with no column request pending (registers only)
    const bool lane_on = m_lane != 0 && m_slot_ticks >= 2;
    std::vector<bool> lane_cand(np, false);
    bool lane_col_cur = false, lane_col_oth = false;
    if (lane_on) {
      std::vector<bool> bank_busy(m_num_banks, false);
      for (int p = 0; p < np; p++) if (req_ok[p] && m_cls[p] == CL_COL) bank_busy[bank_of(p)] = true;
      for (int p = 0; p < np; p++) {
        if (!req_ok[p]) continue;
        if (m_cls[p] == CL_COL) {
          if ((dir_of(p) ? 1 : 0) == cur) lane_col_cur = true; else lane_col_oth = true;
          continue;
        }
        if (bank_busy[bank_of(p)]) continue;
        if ((m_cls[p] == CL_ACT && (m_lane & 2)) || (m_cls[p] == CL_PRE && (m_lane & 1))) lane_cand[p] = true;
      }
    }
    const bool ride = any_of(lane_cand);
    const bool lane_any_col_ok = lane_col_cur || (lane_col_oth && xdir_ok);
    // the hint is a request of its own class
    const bool hint_is_col = m_hint.cls == CL_COL;
    const int hint_dir = m_hint.vld ? (dir_of(m_hint.pair) ? 1 : 0) : -1;
    const bool hint_ok = m_hint.vld && !(m_batch_done && hint_dir == cur && oth_req_any) &&
                         (!hint_is_col || hint_dir == cur || xdir_ok);

    // ---- FIRE: the winner against the live head and the live timers ----
    const Win W = m_win;
    bool class_ok = false, timers_live = false, timer_ok = false, la_ok = false;
    int live_cmd = -1;
    if (W.vld) {
      const Head& h = m_heads[W.pair];
      if (h.vld) {
        class_ok = (W.cls == CL_COL && h.is_col) || (W.cls == CL_ACT && h.cmd == m_cmd_act && !ref_pending) ||
                   (W.cls == CL_PRE && h.cmd == m_cmd_prepb);
      }
      if (class_ok) {
        live_cmd = h.cmd;
        timers_live = check_timing(h.cmd, h.it->addr_vec);
        if (timers_live && !ap_seq_ok(h.cmd, h.it->addr_vec, m_clk)) { timers_live = false; s_ap_seq_holds++; }
        timer_ok = timers_live && (h.cmd != m_cmd_act || rank_ok_registered());
        la_ok = bank_la_ok(h.cmd, h.it->addr_vec);
      }
    }
    // lane_idle 2: the lane's registered alone-fire takes this slot's row; the main fires a column beside it or holds
    const bool dmd_fire = fire_allowed && W.vld && class_ok && timer_ok && !(m_lane_alone_pending && W.cls != CL_COL);
    const bool win_xdir_col = W.vld && W.cls == CL_COL && (dir_of(W.pair) ? 1 : 0) != cur && col_pend[cur] && !m_batch_done;
    const bool hold_next = W.vld && class_ok && la_ok && !dmd_fire && !win_xdir_col;
    // the fired candidate's flags, read before the pop
    const bool fired_col = dmd_fire && W.cls == CL_COL;
    // mc_page_policy's background close takes a slot no demand command does (decided here, issued in the fire block)
    const bool to_fire = !dmd_fire && fire_allowed && timeout_on() && m_to_req && m_bank_open_row[m_to_bank] >= 0 &&
                         !(W.vld && bank_of(W.pair) == m_to_bank) && check_timing(m_cmd_prepb, m_bank_open_av[m_to_bank]);
    const bool main_idle = fire_allowed && !dmd_fire && !to_fire;
    const int fired_pair = dmd_fire ? W.pair : -1;
    const int fired_bank = dmd_fire ? bank_of(W.pair) : -1;
    const int fired_dir = dmd_fire ? (dir_of(W.pair) ? 1 : 0) : -1;
    bool w_bsr = false, w_bempty = true, w_hit = false, other_pair_hit = false;
    if (W.vld) {
      const Head& h = m_heads[W.pair];
      w_bsr = h.vld && h.behind_same_row;
      w_bempty = !h.vld || !h.behind_vld;
      w_hit = h.vld && h.is_col;
      const Head& o = m_heads[W.pair ^ 1];
      other_pair_hit = o.vld && o.is_col;
    }
    const bool w_ap_policy = ap_policy(W.vld ? bank_of(W.pair) : -1, w_bsr, w_bempty, other_pair_hit);
    bool fired_ap = false;
    int fired_cmd = -1;   // the command as issued (the AP variant when it closes)
    if (dmd_fire) {
      const Head& h = m_heads[W.pair];
      fired_cmd = h.cmd;
      if (fired_col && w_ap_policy) {
        const int apc = h.cmd == m_cmd_rd ? m_cmd_rda : m_cmd_wra;
        if (check_timing(apc, h.it->addr_vec)) { fired_cmd = apc; fired_ap = true; }
      }
    }
    // the stats of the fire stage
    s_hold_slots[cur]++;
    if (W.vld && !class_ok) s_stale_picks++;
    else if (fire_allowed && W.vld && class_ok && !dmd_fire) { if (timers_live) s_rank_ok_holds++; else s_win_holds++; }
    else if (!W.vld) s_empty_slots++;

    // ---- the next-op hint from this fire ----
    Win hint_nxt{};
    if (dmd_fire) {
      int t = 255, cls = CL_NONE;
      if (W.cls == CL_ACT) { t = m_t_rcd; cls = CL_COL; }
      else if (W.cls == CL_PRE) { t = m_t_rp; cls = CL_ACT; }
      else if (!fired_ap && !w_bsr && !w_bempty && !other_pair_hit) { t = fired_dir ? m_t_wr : m_t_rtp; cls = CL_PRE; }
      if (cls != CL_NONE && t <= m_pick_la && !(m_pick_la > 0 && t <= m_la_short)) hint_nxt = Win{true, W.pair, cls};
    }
    // ---- the short-hop speculation on the winner (registers only) ----
    Win spec{};
    if (m_pick_la > 0 && W.vld) {
      bool other_req = false;
      for (int p = 0; p < np; p++) if (p != W.pair && req_ok[p]) other_req = true;
      const int t_col_pre = dir_of(W.pair) ? m_t_wr : m_t_rtp;
      if (W.cls == CL_ACT && m_t_rcd <= m_la_short) spec = Win{true, W.pair, CL_COL};
      else if (W.cls == CL_PRE && m_t_rp <= m_la_short) spec = Win{true, W.pair, CL_ACT};
      else if (W.cls == CL_COL && !w_ap_policy && !w_bsr && !w_bempty && !other_pair_hit && t_col_pre <= m_la_short)
        spec = Win{true, W.pair, CL_PRE};
      else if (W.cls == CL_COL && w_bsr && w_hit && !w_ap_policy && m_t_ccd <= m_la_short && !other_req)
        spec = Win{true, W.pair, CL_COL};
    }

    // ---- SELECT: next slot's fresh pick ----
    const int rotor_eff = W.vld ? (W.pair + 1) % np : m_rotor;
    const bool columns_first = !m_alternate || m_last_was_row || ride;
    const std::vector<bool>* sel = nullptr;
    std::vector<bool> hint_vec(np, false);
    if (m_hint.vld) hint_vec[m_hint.pair] = true;
    int src = SRC_NONE;
    if (columns_first) {
      if (hint_ok && hint_is_col)            { sel = &hint_vec; src = SRC_HINT; }
      else if (any_of(req_col_dir))          { sel = &req_col_dir; src = SRC_CDIR; }
      else if (any_of(req_col) && xdir_ok)   { sel = &req_col; src = SRC_COL; }
      else if (hint_ok)                      { sel = &hint_vec; src = SRC_HINT; }
      else                                   { sel = &req_row_pref; src = SRC_ROW; }
    } else {
      if (hint_ok && !hint_is_col)           { sel = &hint_vec; src = SRC_HINT; }
      else if (any_of(req_row))              { sel = &req_row_pref; src = SRC_ROW; }
      else if (hint_ok)                      { sel = &hint_vec; src = SRC_HINT; }
      else if (any_of(req_col_dir))          { sel = &req_col_dir; src = SRC_CDIR; }
      else if (xdir_ok)                      { sel = &req_col; src = SRC_COL; }
    }
    int pick_pair = sel ? rr_pick(*sel, rotor_eff) : -1;
    const bool pick_vld = pick_pair >= 0;
    int pick_cls = CL_NONE;
    if (pick_vld) {
      pick_cls = src == SRC_ROW ? m_cls[pick_pair] : src == SRC_HINT ? m_hint.cls : CL_COL;
      if (hint_ok && *sel == hint_vec) pick_cls = m_hint.cls;
    }
    // the lane's pick: ACT before PRE, the rotor inside the class
    int lane_pick = -1;
    if (lane_on) {
      std::vector<bool> act_set(np, false), pre_set(np, false);
      bool any_act = false;
      for (int p = 0; p < np; p++) {
        if (!lane_cand[p]) continue;
        if (m_cls[p] == CL_ACT) { act_set[p] = true; any_act = true; } else pre_set[p] = true;
      }
      lane_pick = rr_pick(any_act ? act_set : pre_set, rotor_eff);
      // lane_avoid_main: next slot's main winner (held, speculated or picked) owns its bank; a lane command to it
      // would only clash, so take another candidate of the same class when there is one
      const int main_nxt = m_lane_avoid_main == 1 ? (W.vld ? W.pair : -1)
                         : hold_next || spec.vld ? (W.vld ? W.pair : -1) : (pick_vld ? pick_pair : -1);
      if (m_lane_avoid_main > 0 && lane_pick >= 0 && main_nxt >= 0 && bank_of(lane_pick) == bank_of(main_nxt)) {
        std::vector<bool>& set = any_act ? act_set : pre_set;
        std::vector<bool> alt = set;
        for (int p = 0; p < np; p++) if (alt[p] && bank_of(p) == bank_of(main_nxt)) alt[p] = false;
        if (any_of(alt)) lane_pick = rr_pick(alt, rotor_eff);
      }
    }

    // ---- the lane's fire: beside this slot's column fire, never to the main winner's bank ----
    const Win L = m_lane_w;
    bool l_class_ok = false, l_timer_ok = false, l_la_ok = false;
    const bool l_clash = W.vld && L.vld && bank_of(L.pair) == bank_of(W.pair);
    if (lane_on && L.vld) {
      const Head& h = m_heads[L.pair];
      if (h.vld) {
        l_class_ok = (L.cls == CL_ACT && h.cmd == m_cmd_act && !ref_pending) || (L.cls == CL_PRE && h.cmd == m_cmd_prepb);
      }
      if (l_class_ok) {
        // at the slot tick, not the odd tick it fires on: the RTL's counters see the cycle, not the phase
        l_timer_ok = m_device.check_timing(h.cmd, h.it->addr_vec, m_clk) && ap_seq_ok(h.cmd, h.it->addr_vec, m_clk) &&
                     (h.cmd != m_cmd_act || rank_ok_registered());
        l_la_ok = bank_la_ok(h.cmd, h.it->addr_vec);
      }
    }
    const bool l_ok = lane_on && L.vld && l_class_ok && !l_clash;
    const bool l_alone = l_ok && l_timer_ok && !fired_col &&
                         ((m_lane_idle == 1 && main_idle) || (m_lane_idle == 2 && m_lane_alone_pending));
    const bool l_fire = l_ok && l_timer_ok && (fired_col || l_alone);
    const bool l_hold = l_ok && !l_fire && l_la_ok;
    Win lane_hint{};
    if (l_fire) {
      const Head& h = m_heads[L.pair];
      m_lane_pending = true;
      if (l_alone) s_lane_alone++;
      m_lane_cmd = h.cmd;
      m_lane_addr = h.it->addr_vec;
      if (!h.it->is_stat_updated) { ReqBuffer::iterator it = h.it; update_request_stats(it); }
      m_slot_cmds.push_back(CmdEv{L.cls, bank_of(L.pair), row_of(*h.it), false, false});
      if (L.cls == CL_ACT) {
        note_act(m_clk);
        m_bank_ap[bank_of(L.pair)] = false;
        m_bank_act_clk[bank_of(L.pair)] = m_clk;
        m_bank_open_row[bank_of(L.pair)] = row_of(*h.it);
        m_bank_open_av[bank_of(L.pair)] = h.it->addr_vec;
        if (m_t_rcd <= m_pick_la && !(m_pick_la > 0 && m_t_rcd <= m_la_short)) lane_hint = Win{true, L.pair, CL_COL};
      } else {
        note_close(bank_of(L.pair));
        m_bank_open_row[bank_of(L.pair)] = -1;
        if (m_t_rp <= m_pick_la && !(m_pick_la > 0 && m_t_rp <= m_la_short)) lane_hint = Win{true, L.pair, CL_ACT};
      }
    } else if (l_hold) {
      s_lane_holds++;
    }

    if (dbg()) {
      std::cout << "[sku]   depth";
      for (int b = 0; b < m_num_banks; b++) {
        int n[2] = {0, 0};
        for (int d = 0; d < 2; d++) for (auto& r : (d ? m_write_buffer : m_read_buffer).buffer) if (m_device.get_flat_bank_id(r.addr_vec) == b) n[d]++;
        std::cout << " " << n[0] << "/" << n[1];
      }
      std::cout << " staged " << m_staged[0].size() << "/" << m_staged[1].size() << std::endl;
      std::cout << "[sku]   req:";
      for (int p = 0; p < np; p++) if (m_req[p]) std::cout << " p" << p << cls_name(m_cls[p]) << (m_stale[p] ? "*" : "");
      std::cout << " | win " << (W.vld ? std::to_string(W.pair) + cls_name(W.cls) : "-")
                << (W.vld ? (class_ok ? (dmd_fire ? " FIRE" : hold_next ? " hold" : " wait") : " stale") : "")
                << " | pick " << (pick_vld ? std::to_string(pick_pair) + cls_name(pick_cls) : "-") << " src " << src
                << (spec.vld ? " spec" : "") << " colfirst " << columns_first << " ride " << ride
                << " | lane " << (L.vld ? std::to_string(L.pair) + cls_name(L.cls) : "-")
                << (l_fire ? " FIRE" : l_hold ? " hold" : "") << " lpick " << lane_pick
                << " | hint " << (m_hint.vld ? std::to_string(m_hint.pair) + cls_name(m_hint.cls) : "-") << std::endl;
    }

    // ---- next state: the winner, the stale mask, the lane, the hint ----
    Win win_nxt;
    if (hold_next) win_nxt = W;
    else if (spec.vld) { win_nxt = spec; s_spec_loads++; }
    else { win_nxt = Win{pick_vld, pick_vld ? pick_pair : 0, pick_cls}; if (pick_vld && src == SRC_HINT) s_hint_picks++; }
    std::vector<bool> stale_nxt(np, false);
    auto stale_if = [&](int p, int cls) {
      const Head& h = m_heads[p];
      const bool bsr = h.vld && h.behind_same_row;
      const bool ap = m_ap_stale && cls == CL_COL && (m_page_close || (m_close_on_drain && !bsr));
      return cls != CL_COL || !bsr || ap;
    };
    if (hold_next) { if (stale_if(W.pair, W.cls)) stale_nxt[W.pair] = true; }
    else if (spec.vld) { if (stale_if(W.pair, spec.cls)) stale_nxt[W.pair] = true; }
    else if (pick_vld && stale_if(pick_pair, pick_cls)) stale_nxt[pick_pair] = true;
    if (fired_col && (w_bempty || (m_ap_fire_stale && fired_ap))) stale_nxt[fired_pair] = true;
    Win lane_nxt{};
    if (l_hold) {
      lane_nxt = L;
      if (lane_any_col_ok) stale_nxt[L.pair] = true;
    } else if (lane_pick >= 0) {
      lane_nxt = Win{true, lane_pick, m_cls[lane_pick]};
      stale_nxt[lane_pick] = true;
    }
    if (l_fire) stale_nxt[L.pair] = true;
    const Win hint_reg = hint_nxt.vld ? hint_nxt : lane_hint;

    // ---- the direction register ----
    bool dir_nxt = m_dir;
    int batch_nxt = m_batch;
    int cause = -1;
    const bool win_row_cur = W.vld && W.cls != CL_COL && (dir_of(W.pair) ? 1 : 0) == cur;
    if (fired_col && fired_dir != cur && m_dir_flip) {
      // the leftover fires: the pick made before the flip; the direction and its batch stand
    } else if (fired_col && fired_dir != cur) {
      dir_nxt = fired_dir == 1; batch_nxt = 1; cause = 0;
    } else if (m_dir_mode == 1 && cur == 0 && m_press) {
      dir_nxt = true; batch_nxt = 0; cause = 4;                     // write starvation: the writes' turn
    } else if (!col_pend[cur] && col_any[1 - cur] && !hold_idle && !(row_any[cur] || win_row_cur)) {
      dir_nxt = !m_dir; batch_nxt = 0; cause = 1;
    } else if (m_batch_done && col_any[1 - cur]) {
      dir_nxt = !m_dir; batch_nxt = 0; cause = 2;
    } else if (fired_col && m_batch < 255) {
      batch_nxt = m_batch + 1;
    }
    const bool flip = dir_nxt != m_dir;
    if (flip) {
      if (m_debug) {
        std::cout << "[sku] clk " << m_clk << " FLIP cause " << cause << " from dir " << m_dir << " batch " << m_batch
                  << " rd " << m_read_buffer.size() << " wr " << m_write_buffer.size() << std::endl;
      }
      s_dir_flips++;
      if (cause == 0) s_dir_flips_fire++;
      else if (cause == 1) s_dir_flips_drain++;
      else s_dir_flips_cap++;
      if (m_batch == 0) s_zero_col_turns++;
      if (m_dir) s_wr_turns++; else s_rd_turns++;
    }

    // ---- the fire itself (pops the head: nothing above reads the heads after this) ----
    if (dmd_fire) {
      Head& h = m_heads[W.pair];
      h.it->command = fired_cmd;
      if (fired_col) {
        if (fired_ap) { h.it->final_command = fired_cmd; s_ap_cols++; }
        s_main_col++;
        s_cols[fired_dir]++;
        if (fired_dir != cur) s_xdir_cols++;
        m_bank_ap[fired_bank] = fired_ap;
        if (fired_ap) {
          m_bank_ap_row[fired_bank] = row_of(*h.it); m_bank_open_row[fired_bank] = -1;
          // ap_seq: the self-close fires the slot both counters reach zero (tRAS from the ACT, the column's
          // recovery from this slot) and reloads the path's tRP; the ACT may follow at that slot
          const Clk_t fire_slot = std::max(slot_of(m_bank_act_clk[fired_bank]) + static_cast<Clk_t>(m_seq_t_ras),
                                           slot_of(m_clk) + static_cast<Clk_t>(fired_dir ? m_seq_t_wr : m_seq_t_rtp));
          m_ap_ready_slot[fired_bank] = fire_slot + static_cast<Clk_t>(std::max(1, fired_dir ? m_t_rp_ap_wr : m_t_rp_ap_rd));
          m_ap_fire_clk[fired_bank] = fire_slot * static_cast<Clk_t>(m_slot_ticks);
        }
        m_slot_cmds.push_back(CmdEv{CL_COL, fired_bank, row_of(*h.it), fired_ap, false});
      } else {
        s_main_row++;
        s_rows[fired_dir]++;
        if (W.cls == CL_ACT) {
          note_act(m_clk); m_bank_ap[fired_bank] = false; m_bank_act_clk[fired_bank] = m_clk;
          m_bank_open_row[fired_bank] = row_of(*h.it);
          m_bank_open_av[fired_bank] = h.it->addr_vec;
        }
        if (W.cls == CL_PRE) { note_close(fired_bank); m_bank_open_row[fired_bank] = -1; }
        m_slot_cmds.push_back(CmdEv{W.cls, fired_bank, row_of(*h.it), false, false});
      }
      if (dbg()) std::cout << "[sku]   fire p" << W.pair << " cmd " << fired_cmd << (fired_ap ? " AP" : "") << std::endl;
      issue(h.it, *h.buf);
    } else if (to_fire) {
      // mc_page_policy's background close: the pick's lowest-priority command, into a slot no demand command
      // takes (and never the winner's bank), on a row whose idle timer expired with no head hitting it
      m_device.issue_command(m_cmd_prepb, m_bank_open_av[m_to_bank], m_clk);
      note_close(m_to_bank);
      m_bank_open_row[m_to_bank] = -1;
      m_slot_cmds.push_back(CmdEv{CL_PRE, m_to_bank, -1, false, true});
      s_to_pre++;
      if (dbg()) std::cout << "[sku]   timeout PRE bank " << m_to_bank << std::endl;
    }

    // ---- commit the registers ----
    m_req = req_nxt;
    m_cls = cls_nxt;
    m_stale = stale_nxt;
    m_win = win_nxt;
    m_lane_w = lane_nxt;
    m_hint = hint_reg;
    if (dmd_fire) { m_last_was_row = !fired_col; m_rotor = (fired_pair + 1) % np; }
    m_col_more[0] = fired_col && fired_dir == 0 && w_bsr;
    m_col_more[1] = fired_col && fired_dir == 1 && w_bsr;
    if (m_dir_mode == 1) {
      // starvation, registered from this slot's write heads and the counter
      bool wr_queued = false;
      for (int p = 0; p < np; p++) if (m_heads[p].vld && dir_of(p)) wr_queued = true;
      // the RTL's r_wr_starved: the compare on the counter's CURRENT value, registered (mc_cmd_arb_bank g_rd_prio),
      // so the flag is a slot behind the count; then the count (clear on a write column or no write head,
      // saturating at 12 bits)
      m_press = m_wr_starve > 0 && m_wr_wait >= m_wr_starve;
      if (fired_col && fired_dir == 1) m_wr_wait = 0;
      else if (!wr_queued) m_wr_wait = 0;
      else if (m_wr_wait < 4095) m_wr_wait++;
    }
    m_dir = dir_nxt;
    m_dir_flip = flip;
    m_batch = batch_nxt;
    {
      // the hold's cap: symmetric = the batch cap both ways; read priority = none on a read hold, wr_burst on
      // a write hold
      const int cap = m_dir_mode != 1 ? m_dir_batch_max : !dir_nxt ? 0 : m_wr_burst;
      m_batch_done = cap != 0 && batch_nxt >= cap;
    }
    bump_idle(flip || (dmd_fire && fired_dir == cur));
    // lane_idle 2: an idle main slot with a lane winner ready arms the alone-fire for the next slot
    m_lane_alone_pending = m_lane_idle == 2 && main_idle && l_ok && l_timer_ok && !l_fire;
    page_policy_slot(row_at_start, ord_now);
    // deadlock detector: queued requests and no command for 4096 slots is a modelling error, not a stall
    if (dmd_fire || (m_read_buffer.size() + m_write_buffer.size() + m_staged[0].size() + m_staged[1].size()) == 0) {
      m_stuck = 0;
    } else if (++m_stuck > 4096) {
      std::string msg = "GraniteSKU: no command for 4096 slots with requests queued at clk " + std::to_string(m_clk) +
                        " (dir " + std::to_string(m_dir) + " batch " + std::to_string(m_batch) + " idle " +
                        std::to_string(m_idle) + " last_was_row " + std::to_string(m_last_was_row) + " win " +
                        (m_win.vld ? std::to_string(m_win.pair) + cls_name(m_win.cls) : "-") + ") req:";
      for (int p = 0; p < np; p++) if (m_req[p]) msg += " p" + std::to_string(p) + cls_name(m_cls[p]) + (m_stale[p] ? "*" : "");
      msg += " heads:";
      for (int p = 0; p < np; p++) if (m_heads[p].vld) msg += " p" + std::to_string(p) + "(cmd " + std::to_string(m_heads[p].cmd) + ")";
      throw std::runtime_error(msg);
    }
  }

  void bump_idle(bool reset) {
    if (reset) m_idle = 0;
    else if (m_idle < 255) m_idle++;
  }

  // ---- mc_page_policy ----
  bool timeout_on() const { return !m_page_close && (m_page_mode == 3 || m_page_mode == 4); }
  // the pick's auto-precharge decision for the column firing now (w_sel_ap): the runtime policy owns it in the
  // static modes; otherwise the flat rule, or the exact close-on-drain term -- which in the hybrid applies on a
  // drained queue only where the bank's history arms it (ap_conflict_only / drain_close_ok)
  bool ap_policy(int bank, bool bsr, bool bempty, bool other_hit) const {
    if (m_page_close || m_page_mode == 2) return !(m_ap_sibling_hold && (bsr || other_hit));
    if (m_page_mode == 1 || m_page_mode == 3) return false;
    const bool conflict_only = m_page_mode == 4;
    return m_close_on_drain && !bsr && !(conflict_only && bempty && bank >= 0 && !m_drain_ok[bank]);
  }
  // the policy's registers, once per slot: the drain-arm history from the issued command stream (one slot late
  // with PRED_CMD_REG, as the bank-pick build's predictor reads it), the idle timers from the live stream and the
  // registered open-row demand, and next slot's drain_close_ok and background-close request from this slot's registers
  void page_policy_slot(const std::vector<int>& row_at_start, const std::vector<bool>& ord_now) {
    const bool ton = timeout_on();
    const std::vector<CmdEv>& view = m_pred_cmd_reg ? m_prev_cmds : m_slot_cmds;
    std::vector<bool> drain_ok_nxt(m_num_banks, false);
    bool to_req_nxt = false;
    int to_bank_nxt = 0;
    for (int b = m_num_banks - 1; b >= 0; b--) {
      drain_ok_nxt[b] = ton && pp_drain_arm[b] && !pp_keep_open[b];
      if (ton && pp_expired[b] && row_at_start[b] >= 0 && !m_ord[b] && !pp_keep_open[b]) { to_req_nxt = true; to_bank_nxt = b; }
    }
    const int cols_sat = (1 << 4) - 1;   // COLCW = clog2(DRAIN_ARM_MAX_COLS + 2) bits, saturating
    // the history compares the (delayed) command against the row image as it stood when the command fired: with
    // PRED_CMD_REG the RTL's registered image lags the fire by the same cycle the command view does (an ACT's bank
    // reads closed, with the previous row in r_last_row, both when it fires and a cycle later)
    const std::vector<int>& img = m_pred_cmd_reg ? m_row_img_prev : row_at_start;
    for (int b = 0; b < m_num_banks; b++) {
      const bool img_active = img[b] >= 0;
      const bool active = row_at_start[b] >= 0;
      if (img_active) { pp_last_row[b] = img[b]; pp_last_vld[b] = true; }
      if (!ton) { pp_last_vld[b] = false; pp_drain_arm[b] = false; pp_row_cols[b] = 0; }
      for (const CmdEv& e : view) {
        if (e.bank != b) continue;
        if (e.cls == CL_PRE) {
          pp_ap_closed[b] = false;
          pp_to_closed[b] = e.to;
          if (!e.to) pp_keep_open[b] = false;                     // a real row change
        }
        if (e.cls == CL_COL && e.ap) { pp_to_closed[b] = true; pp_ap_closed[b] = true; }   // a predicted close
        if (e.cls == CL_ACT) {
          if (pp_to_closed[b] && e.row == pp_last_row[b]) pp_keep_open[b] = true;        // we closed a row we needed
          pp_drain_arm[b] = pp_last_vld[b] && e.row != pp_last_row[b] &&
                            (pp_row_cols[b] <= m_drain_arm_max_cols || !pp_to_closed[b] || pp_ap_closed[b]);
          pp_row_cols[b] = 0;
        } else if (e.cls == CL_COL && pp_row_cols[b] < cols_sat) {
          pp_row_cols[b]++;
        }
      }
      if (!ton) pp_keep_open[b] = false;
      // the idle timer: any command to the bank this slot, or queued demand for its open row, re-warms it
      bool cmd_here = false;
      for (const CmdEv& e : m_slot_cmds) if (e.bank == b) cmd_here = true;
      if (!ton || !active) {
        pp_idle[b] = 0;
        pp_expired[b] = pp_expired[b] && active;
      } else if (cmd_here || m_ord[b]) {
        pp_idle[b] = m_tr_init;
        pp_expired[b] = false;
      } else if (pp_idle[b] != 0) {
        if (pp_idle[b] == 1 && m_tr_init != 0) pp_expired[b] = true;
        pp_idle[b]--;
      }
    }
    m_drain_ok = drain_ok_nxt;
    m_to_req = to_req_nxt;
    m_to_bank = to_bank_nxt;
    m_ord = ord_now;
    m_prev_cmds = m_slot_cmds;
    m_row_img_prev = row_at_start;
    m_slot_cmds.clear();
  }

  // the lane's command on the odd tick, timed at its slot (the pick checked the slot tick; the main
  // column that fired beside it cannot close an ACT's or a PRE's timers, so the re-check is a guard).
  // The DRAM is stamped with the slot tick: the RTL's per-cycle counters start there, and every hop
  // from this command (tRRD / tFAW to the next ACT, tRCD to its column, tRP after a PRE) is then the
  // RTL's count of MC cycles, as the main slot's commands already are.
  void fire_lane() {
    if (!m_lane_pending) return;
    m_lane_pending = false;
    const Clk_t slot_clk = m_clk - (m_clk % m_slot_ticks);
    if (!check_timing(m_lane_cmd, m_lane_addr) || !ap_seq_ok(m_lane_cmd, m_lane_addr, m_clk)) {
      s_lane_dropped++;
      return;
    }
    m_device.issue_command(m_lane_cmd, m_lane_addr, slot_clk);
    if (dbg()) std::cout << "[sku] clk " << m_clk << " lane cmd " << m_lane_cmd << " bank " << m_device.get_flat_bank_id(m_lane_addr) << std::endl;
    if (m_lane_cmd == m_cmd_act) s_lane_act++; else s_lane_pre++;
  }

  // issue the request's current command; retire it if that was its last
  void issue(ReqBuffer::iterator it, ReqBuffer& buffer) {
    if (!it->is_stat_updated) update_request_stats(it);
    m_device.issue_command(it->command, it->addr_vec, m_clk);
    if (it->command == it->final_command) {
      if (it->type_id == Request::Type::Read) {
        const size_t lat = static_cast<size_t>(m_clk + m_device.m_spec->read_latency - it->arrive);
        if (lat > s_max_read_latency) s_max_read_latency = lat;
      } else if (it->type_id == Request::Type::Write) {
        const size_t wait = static_cast<size_t>(m_clk - it->arrive);
        if (wait > s_max_write_wait) s_max_write_wait = wait;
      }
      m_pops[it->type_id == Request::Type::Write ? 1 : 0].push_back({m_clk, m_device.get_flat_bank_id(it->addr_vec)});
      retire_request(it, buffer);
    }
  }
};

}  // namespace Ramulator

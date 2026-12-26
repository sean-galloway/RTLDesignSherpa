#ifndef RAMULATOR_CONTROLLER_IMPL_BANK_PICK_CONTROLLER_H
#define RAMULATOR_CONTROLLER_IMPL_BANK_PICK_CONTROLLER_H

#include <string>
#include <vector>

#include "ramulator/controller/impl/mc_plane_controller.h"

namespace Ramulator {

// BANK_PICK (common-ip mc_cmd_arb_bank) as a scheduler layer over the shared core: it picks among the store's
// (direction, bank) heads and knows nothing of how the store queues behind them.
//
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
//   * The same-row ACT after a self-close (ap_row_lag, MC-023 item 1): a head
//     of the closed row decodes no ACT before fire + 2 (the row image clears
//     the slot after the fire, then the record re-classifies it): fire -> ACT 4.
class BankPickController : public McPlaneController {
 public:
  void init() override;
  void setup(IFrontEnd* frontend, IMemorySystem* memory_system) override;

 protected:
  BankPickController(const ConfigNode& config, Implementation* parent) : McPlaneController(config, parent) {
  }
  void schedule_slot(bool fire_allowed, bool ref_pending) override;
  std::string dbg_scheduler() const override;

 private:
  // ---- knobs ----
  bool m_ap_act_la = false;     // the lookahead reaches the ACT of a same-row head after an auto-precharge (measured: no; the RTL question)
  bool m_ap_stale = false;      // an auto-precharging column's pair is self-stale after its pick (the RTL question)
  int m_hit_lag = 2;            // slots after a bank's ACT before the decode sees its heads as row hits (registered row image -> record -> request; 1 = the hit read live)
  int m_close_lag = 2;          // slots after a PRE before a head that was HITTING the closed row requests its ACT: the record's hit flag is
                                //   classified against the bank timers' registered row image and registered, the same chain hit_lag counts on the
                                //   way up (proxy: PRE at t, the victim's column request still shown at t + 1, nothing at t + 2, its ACT request at
                                //   t + 3; the model had t + 2). On the open-page mixed cell the holder's PRE at a cap flip closes the waiting
                                //   direction's row, and that slot decides whether the waiter's own re-ACT or the holder's hinted re-ACT takes the
                                //   bank first (memory-controllers MC-021 item 3, 2026-11-19)
  bool m_row_fire_stale = false; // mc_cmd_arb_bank ROW_FIRE_STALE (pumice_core forces it on): a main-lane ACT / PRE masks its pair the
                                //   slot after its fire too, so the row lane does not load the fired pair's leftover request
  bool m_ap_fire_stale = true;  // the pair of a column that fired with auto-precharge is masked the slot after its fire (the RTL since MC-021 step 4; false = the RTL before, whose leftover column request won the select)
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
  bool m_rec_lock = false;      // pumice's record lock (mc_cmd_arb_bank, mc_record_store.md section 5): after a column of a
                                //   record with more bursts behind it (behind_same_row), the next search starts AT that pair and
                                //   its COL -> COL short hop fires whatever else requests. false = granite (the search starts
                                //   past the winner; the hop needs no other requester)
  int m_lane_avoid_main = 0;    // PROBE (granite 2026-12-20): the lane's pick skips a bank the main lane owns, unless it is the only
                                //   lane candidate. 0 = the RTL (no exclusion; the clash term blocks the fire and the lane re-picks);
                                //   1 = the REGISTERED main winner's bank (r_win_pair, a flop); 2 = next slot's main winner (held,
                                //   speculated or freshly picked: the select's cone, the exclusion the sys100 build cut for timing)
  int m_lane_idle = 0;          // MC-020: 0 = the lane fires beside a main column only (the RTL); 1 = also into a main slot
                                //   with no command (the live idle-slot fire MC-014 cut); 2 = alone one slot after an idle
                                //   main slot (a registered idle), the main's row winner yielding that slot
  bool m_alternate = true;
  bool m_age_top = false;       // MC-058: the store's aged heads (McHead::aged) at the TOP of the select -- an aged request of
                                //   any class or direction outranks the hint, the direction register and the alternation (the
                                //   2026-10-25 form). false = the RTL as built: age refines the set the class choice left
                                //   (age_refine before rr_onehot), and the row lane reads it the same way. Inert with no aged heads
  int m_age_scope = 0;          // MC-058: where the age tie-break applies. 0 = the RTL (the main select's column and row sets and
                                //   the row lane, both from w_req_aged_row); 1 = not the row lane (the lane round-robins: with the
                                //   main row select and the lane refining the same aged set, both pick the oldest head's ACT and the
                                //   lane, never to the main winner's bank, cannot fire); 2 = the column sets only
  int m_stuck = 0;           // consecutive slots with queued requests and no command: the deadlock detector
  int m_la_short = 0;                                                   // LA - 1: a hop this short is the speculation's

  struct Win { bool vld = false; int pair = 0; int cls = CL_NONE; bool weak = false; };   // weak: r_hint_weak
  enum Src { SRC_NONE = 0, SRC_HINT, SRC_CDIR, SRC_COL, SRC_ROW };

  // ---- registers ----
  std::vector<bool> m_req;    // [pair] the request register (decoded last slot)
  std::vector<int> m_cls;     // [pair] its class
  std::vector<bool> m_aged;   // [pair] r_aged: the request's head was aged at the decode (req && age_exceed)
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
  bool m_lane_alone_pending = false;   // lane_idle 2: the lane fires alone this slot

  // ---- stats ----
  size_t s_main_col = 0;
  size_t s_main_row = 0;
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
  size_t s_win_holds = 0;     // main slots the winner held on a live timer (class applies, bank opens within the pipe)
  size_t s_rank_ok_holds = 0; // ... of which only the registered rank ok was closed
  size_t s_stale_picks = 0;   // main slots the winner's class no longer applied (a stale pick, released)
  size_t s_hint_picks = 0;    // winners loaded from the hint
  size_t s_spec_loads = 0;    // winners loaded from the short-hop speculation
  size_t s_empty_slots = 0;   // main slots with no winner at all
  size_t s_hold_slots[2] = {0, 0};   // main slots while reads / writes hold the register
  size_t s_cols[2] = {0, 0};         // read / write columns fired
  size_t s_rows[2] = {0, 0};         // read / write row commands fired from the main slot
  size_t s_xdir_cols = 0;            // columns of the non-holding direction (the register follows each one)

  // the record's hit flag: a bank's heads read as row hits from hit_lag slots after its ACT (the bank timers'
  // registered row image, one cycle stale, registered into the head record; the request register is the decode's)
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
  // rr_onehot with the age tie-break (mc_cmd_arb_bank age_refine): the aged members of the set if it has any, then the rotor
  int rr_pick_aged(const std::vector<bool>& set, int from, bool use_age = true) const {
    if (!use_age) return rr_pick(set, from);
    const int np = 2 * m_num_banks;
    std::vector<bool> a(np, false);
    bool any = false;
    for (int p = 0; p < np; p++) if (set[p] && m_aged[p]) { a[p] = true; any = true; }
    return rr_pick(any ? a : set, from);
  }
  static bool any_of(const std::vector<bool>& v) {
    for (bool b : v) if (b) return true;
    return false;
  }

  void decode(bool ref_pending, std::vector<bool>& req_nxt, std::vector<int>& cls_nxt);
  void bump_idle(bool reset) {
    if (reset) m_idle = 0;
    else if (m_idle < 255) m_idle++;
  }
};

}  // namespace Ramulator

#endif  // RAMULATOR_CONTROLLER_IMPL_BANK_PICK_CONTROLLER_H

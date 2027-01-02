#ifndef RAMULATOR_CONTROLLER_IMPL_MC_PLANE_CONTROLLER_H
#define RAMULATOR_CONTROLLER_IMPL_MC_PLANE_CONTROLLER_H

#include <deque>
#include <fstream>
#include <memory>
#include <string>
#include <unordered_map>
#include <vector>

#include "ramulator/controller/controller_base.h"
#include "ramulator/controller/impl/mc_store.h"

namespace Ramulator {

// The core every mem-ctrl-ip controller model shares (memory-controllers MC-053): the slot clock, the DRAM and
// rank timers as the RTL counts them, refresh, the page policy, and the issue of commands. The planes under
// study plug into it:
//   * the STORE (mc_store.h) is an object the concrete controller creates in init();
//   * the SCHEDULER is a layer derived from this class that implements schedule_slot() (bank_pick_controller.h).
// The AXI4 and DFI planes are fixed inputs: one beat = one DRAM burst, one command slot per MC cycle.
//
//   * One command slot per MC cycle. The controller ticks at CK; the main slot
//     is every slot_ticks-th tick (2: DFI 1:2, the column on phase 0) and the
//     only command the other tick may carry is the row lane's (the scheduler's). The
//     timing preset is the host's MC-cycle derivation in CK (DDR2 preset
//     DDR2_GRANITE_SKU100), so a constraint measured between two main-slot
//     commands rounds exactly as the RTL's MC-cycle counters do.
//   * The auto-precharge SELF-CLOSE is the RTL's (ap_seq, memory-controllers MC-020 decision 2): the bank
//     timer fires it the MC cycle both its counters reach zero -- tRAS from the ACT, tRTP / tWR from the
//     column -- and reloads a tRP of its own for the next ACT (t_rp_ap_rd / t_rp_ap_wr, the TIMINGS_RP_AP
//     fields; -1 = the shared tRP, the RTL before the fields). The DRAM spec's RDA / WRA -> ACT terms stay
//     and the later of the two binds. Before this term the model took the CK-exact distance alone, which on
//     the phase-exact counters is one MC cycle short of the RTL's 5 + 2 on every close-page read chain.
//   * Auto-precharge (CLOSE_ON_DRAIN): a column closes its row when the entry
//     behind it in its bank queue is not the same row (the store's header
//     bit); page_close makes every column close (the board's close_page).
//   * Refresh: the AllBank manager demands REFab every nREFI; while it is
//     pending nothing else fires (the demand block), the open rows close
//     (PREab, where the RTL drains per-bank PREs) and REFab follows; then
//     (rfc_block, MC-023 item 4) the pick core's tRFC counter, loaded the
//     slot after the grant, holds every demand request and fire until it
//     reads zero, so the first ACT fires at grant + 1 + tRFC + 2.
//     ref_drain_pb (MC-023 item 4, off by default) drains the RTL's way instead
//     of the PREab: one PREpb a slot off the registered row image, a lost slot
//     after each, the REF once the image shows every bank closed.
//   * The read return path (ret_mode), the AXI4 plane's, shared by every flavor. A ticket is one read
//     request (one DRAM burst); its data is in the return buffer ret_lat MC cycles after its column issues
//     and leaves on R one ticket per ret_drain MC cycles (the R beats of one burst). A read's frontend
//     callback is its drain, so the bandwidth and the in-flight bound are the return path's.
//       0  none: the read completes read_latency after its column (Ramulator's own; the model before 2026-12-22)
//       1  AR-order ring (mc_rd_return_ring, mc_axi4_plane: granite, gabbro): a ticket per read at admission,
//          in AR order; a full ring refuses the read; release in AR order across every id. The intake takes
//          ALL of an AR's tickets when it accepts the AR (one per sub-read, consecutive), so with the AXI
//          identity in the trace a burst's first beat reserves its whole length and the rest are never
//          refused (beat by beat, a ring filling mid-burst deadlocked rhyolite: the burst's record headed a
//          pair whose older read could not drain behind it, 2026-12-22); without it each request is one AR
//       2  per-id ring (mc_rd_return_ring_id, PER_ID = 1; retired in RTL with pumice's pre-record planes): as 1,
//          but a read leaves once its data is back and every older read of its id has left
//       3  issue FIFO (mc_rec_rd_return, mc_axi4_rec_plane: pumice's record store): the ticket is taken at
//          the column; a read column is not eligible while the FIFO is full; release in issue order, so
//          same-id reads must issue in AR order (the store's same-id gate)
class McPlaneController : public ControllerBase {
 public:
  void init() override;
  void setup(IFrontEnd* frontend, IMemorySystem* memory_system) override;
  bool send(Request& req) override;
  void tick() override;

 protected:
  McPlaneController(const ConfigNode& config, Implementation* parent) : ControllerBase(config, parent) {
  }

  // ---- what a concrete model supplies ----
  virtual const char* model_name() const = 0;
  // Pick and fire this main slot's commands. fire_allowed = false while refresh or tRFC holds the demand.
  virtual void schedule_slot(bool fire_allowed, bool ref_pending) = 0;
  // The scheduler's registers for the debug line.
  virtual std::string dbg_scheduler() const { return ""; }
  std::unique_ptr<McStore> m_store;
  McStoreEnv store_env() {
    return McStoreEnv{m_device,     m_read_buffer, m_write_buffer, m_clk,
                      m_slot_ticks, m_row_level,   m_num_banks,    [this] { return dbg(); }};
  }

  // ---- knobs ----
  int m_slot_ticks = 2;
  bool m_req_bank_timing = true;  // a request needs the BANK's timers only; rank-level terms gate the fire (the RTL decode)
  int m_pick_la = 2;            // LA: the decode's lookahead and the hint's reach, in slots (0 = every hop pays the pipe)
  int m_rank_ok_lag = 0;        // the ACT's rank-level ok seen this many slots late (1 = the N+1 global timers before memory-controllers BUG-004, 2026-11-18)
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
  int m_lane = 3;
  bool m_lane_phys = false;   // lane_phys: the device is told a lane command's physical CK, not the slot tick it was chosen on
  bool m_close_on_drain = true;
  bool m_page_close = false;
  bool m_ap_sibling_hold = false; // mc_cmd_arb_bank AP_SIBLING_HOLD (MC-034; granite 2026-12-19): a close-page auto-precharge
                                //   is withheld while a same-row entry is live behind the column (behind_same_row) or the
                                //   other direction's head hits the row (w_hit[pair ^ 1]); false = every close-page column closes
  // pumice_core's forced BANK_PICK knobs (BP_AP_DRAIN_ARMED, BP_DRAIN_CLOSE_ARMED) and its page policy's
  // PP_OPEN_DRAIN_ARM (MC-053 step 4); all false = granite
  bool m_ap_drain_armed = false;    // AP_DRAIN_ARMED: in the static modes (1..3) a column closes on drain where the
                                    //   bank's history arms it (drain_close_ok), no same row behind, the other head not hitting
  bool m_drain_close_armed = false; // DRAIN_CLOSE_ARMED: the legacy close-on-drain (modes 0 / 4) needs drain_close_ok too
  bool m_open_drain_arm = false;    // OPEN_DRAIN_ARM: the drain-arm history also runs in page mode 0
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
  int m_ret_mode = 0;           // the read return path (the header's list): 0 none, 1 AR ring, 2 per-id ring, 3 issue FIFO
  int m_ret_depth = 32;         // RD_RET_DEPTH: tickets (read bursts) in flight
  int m_ret_lat = 11;           // MC cycles from a read column to its data in the return buffer (mc_agg_cam.md 1.4: column
                                //   to R handshake 11 cycles on the board's harness when R is not back-pressured)
  int m_ret_drain = 0;          // MC cycles a ticket holds R (0 = the burst's AXI beats: nBL / 2 on the x16 64-bit board)
  bool m_debug = false;      // print the slot state and the pick between debug_from and debug_to (CK)
  int m_debug_from = 0;
  int m_debug_to = 0;
  std::string m_cmd_log_path;                 // cmd_log: every ACT / column / PRE the main path and the lane issue, one line each (MC-066's JEDEC checker reads it)
  std::ofstream m_cmd_log;
  std::vector<std::string> m_cmd_names;

  // ---- command ids and MC-cycle hop timers ----
  int m_cmd_act = -1, m_cmd_prepb = -1, m_cmd_prea = -1, m_cmd_rd = -1, m_cmd_wr = -1, m_cmd_rda = -1, m_cmd_wra = -1;
  int m_row_level = -1;
  int m_num_banks = 0;
  int m_t_rcd = 0, m_t_rp = 0, m_t_wr = 0, m_t_rtp = 0, m_t_ccd = 0;   // MC cycles (the host's derivation)
  int m_seq_t_ras = 0, m_seq_t_rtp = 0, m_seq_t_wr = 0;                // the bank timer's self-close counters (MC, on the SKU's phases; ap_seq)
  int m_nRRD_S = 0, m_nRRD_L = 0, m_nFAW = 0;   // CK (the registered rank view); S / L = other / same bank group (DDR2: both nRRD)
  int m_bg_level = -1;                          // the BankGroup level of the device, -1 where it has none (DDR2)                                          // CK (the registered rank view)
  // ---- op classes carried through the pipe ----
  enum Cls { CL_NONE = 0, CL_ACT = 1, CL_COL = 2, CL_PRE = 3 };
  struct CmdEv { int cls = CL_NONE; int bank = -1; int row = -1; bool ap = false; bool to = false; };

  // ---- bank and page state ----
  std::vector<bool> m_bank_ap;           // [bank] closed by an auto-precharge (the un-armed ACT hop)
  std::vector<int> m_bank_ap_row;        // [bank] the row that auto-precharge closed
  std::vector<Clk_t> m_ap_ready_slot;    // [bank] the first slot an ACT may follow the bank's self-close (ap_seq: fire slot + t_rp_ap)
  std::vector<Clk_t> m_ap_fire_clk;      // [bank] the tick of the bank's self-close fire (ap_close_lag gates the ACT request from it)
  std::deque<std::pair<Clk_t, int>> m_act_clks;   // (slot, bank group; -1 = no groups)          // the last ACT issue slots (tRRD / tFAW as the registered ok sees them)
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
  std::vector<CmdEv> m_slot_cmds;         // the commands issued this slot (main, timeout close, lane)
  std::vector<CmdEv> m_prev_cmds;         // ... and last slot's: the history's view with PRED_CMD_REG
  std::vector<int> m_row_img_prev;        // [bank] last slot's row image: the one the delayed command view is compared against
  // the lane's fire, waiting for the odd tick
  bool m_lane_pending = false;
  int m_lane_cmd = -1;
  AddrVec_t m_lane_addr;
  // ---- per-slot work ----
  using Head = McHead;
  std::vector<Head> m_heads;      // [2*bank + dir]
  std::vector<Head> m_oldest;     // the strict FIFO head (for the courtesy term when a peek substitutes)
  // ---- stats ----
  size_t s_slots = 0;
  size_t s_main_maint = 0;
  size_t s_lane_act = 0;
  // bank-group devices only (DDR4): ACTs / columns whose predecessor of the same kind went to the same group (tRRD_L / tCCD_L
  // bind) or another one (tRRD_S / tCCD_S), and the lane's ACTs of the same group; not registered where there are no groups
  size_t s_act_sg = 0, s_act_dg = 0, s_col_sg = 0, s_col_dg = 0, s_lane_act_sg = 0;
  int m_last_act_grp = -1, m_last_col_grp = -1;
  size_t s_lane_pre = 0;
  size_t s_lane_dropped = 0;
  size_t s_max_read_latency = 0;
  size_t s_max_write_wait = 0;
  size_t s_ret_refused = 0;       // reads refused at admission for want of a ring ticket (modes 1, 2)
  size_t s_ret_col_held = 0;      // slots a read column head was held for want of an issue-FIFO ticket (mode 3)
  size_t s_ret_max_wait = 0;      // the longest data-ready -> drain wait, MC cycles (ordering and R back-pressure)
  // ---- the return path's tickets, in allocation order ----
  struct RetTicket { int64_t seq = -1; int axi_id = 0; bool issued = false; Clk_t ready = 0; Request req; };
  std::deque<RetTicket> m_ret;
  std::unordered_map<int, int> m_ret_resv;   // burst serial -> its tickets reserved but not yet taken (modes 1, 2)
  int m_ret_resv_total = 0;
  Clk_t m_ret_next_drain = 0;
  // the read column may issue only with a return ticket for it (mode 3)
  bool ret_col_room() const { return m_ret_mode != 3 || static_cast<int>(m_ret.size()) < m_ret_depth; }
  void ret_drain();

  bool dbg() const { return m_debug && m_clk >= m_debug_from && m_clk < m_debug_to; }
  static int pair_of(int bank, bool dir) { return mc_pair_of(bank, dir); }
  static bool dir_of(int pair) { return (pair & 1) != 0; }
  static int bank_of(int pair) { return pair >> 1; }
  static const char* cls_name(int c) { return c == CL_ACT ? "ACT" : c == CL_COL ? "COL" : c == CL_PRE ? "PRE" : "-"; }

  int row_of(const Request& r) const { return r.addr_vec[m_row_level]; }
  int cls_of_cmd(int cmd) const {
    if (cmd == m_cmd_act) return CL_ACT;
    if (cmd == m_cmd_prepb) return CL_PRE;
    return CL_COL;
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
  bool rank_ok_registered(const AddrVec_t& av) const {
    if (m_rank_ok_lag == 0 || m_act_clks.empty()) return true;
    const Clk_t at = m_clk - static_cast<Clk_t>(m_rank_ok_lag) * m_slot_ticks;
    const int grp = group_of(av);
    // tRRD against every ACT still held: S to another bank group, L to the same one (one value on DDR2, where only
    // the last ACT can bind, so this is the single-ACT test it was)
    for (const auto& a : m_act_clks) {
      const int rrd = (grp >= 0 && a.second == grp) ? m_nRRD_L : m_nRRD_S;
      if (a.first + rrd > at) return false;
    }
    if (m_act_clks.size() >= 4 && m_act_clks[m_act_clks.size() - 4].first + m_nFAW > at) return false;
    return true;
  }
  void note_cmd(int cmd, const AddrVec_t& av, bool lane);
  int group_of(const AddrVec_t& av) const { return m_bg_level >= 0 ? av[m_bg_level] : -1; }
  void note_act(Clk_t slot, const AddrVec_t& av) {
    m_act_clks.emplace_back(slot, group_of(av));
    while (m_act_clks.size() > 4) m_act_clks.pop_front();
  }
  void note_close(int bank);

  // ---- mc_page_policy ----
  bool timeout_on() const { return !m_page_close && (m_page_mode == 3 || m_page_mode == 4); }
  // mc_page_policy w_arm_on: the drain-arm history runs (drain_close_ok can be 1)
  bool arm_on() const { return timeout_on() || (m_open_drain_arm && m_page_mode == 0); }
  bool ap_policy(int bank, bool bsr, bool bempty, bool other_hit) const;
  void page_policy_slot(const std::vector<int>& row_at_start, const std::vector<bool>& ord_now);

  void issue(ReqBuffer::iterator it, ReqBuffer& buffer);

 private:
  void fire_lane();
};

}  // namespace Ramulator

#endif  // RAMULATOR_CONTROLLER_IMPL_MC_PLANE_CONTROLLER_H

#include "ramulator/controller/impl/bank_pick_controller.h"

#include <algorithm>
#include <iostream>
#include <stdexcept>

#include "ramulator/base/param.h"
#include "ramulator/dram/dram_spec.h"

namespace Ramulator {

void BankPickController::init() {
  McPlaneController::init();
  RAMULATOR_PARSE_PARAM(m_ap_act_la, bool, "ap_act_la").default_val(false);
  RAMULATOR_PARSE_PARAM(m_rec_lock, bool, "rec_lock").default_val(false);
  RAMULATOR_PARSE_PARAM(m_ap_stale, bool, "ap_stale").default_val(false);
  RAMULATOR_PARSE_PARAM(m_hit_lag, int, "hit_lag").default_val(2);
  RAMULATOR_PARSE_PARAM(m_close_lag, int, "close_lag").default_val(2);
  RAMULATOR_PARSE_PARAM(m_ap_fire_stale, bool, "ap_fire_stale").default_val(true);
  RAMULATOR_PARSE_PARAM(m_row_fire_stale, bool, "row_fire_stale").default_val(false);
  RAMULATOR_PARSE_PARAM(m_ap_close_lag, int, "ap_close_lag").default_val(0);
  RAMULATOR_PARSE_PARAM(m_ap_row_lag, int, "ap_row_lag").default_val(2);
  RAMULATOR_PARSE_PARAM(m_ap_close_rec, bool, "ap_close_rec").default_val(false);
  RAMULATOR_PARSE_PARAM(m_dir_batch_max, int, "dir_batch_max").default_val(255);
  RAMULATOR_PARSE_PARAM(m_dir_hold_idle, int, "dir_hold_idle").default_val(8);
  RAMULATOR_PARSE_PARAM(m_dir_mode, int, "dir_mode").default_val(0);
  RAMULATOR_PARSE_PARAM(m_wr_starve, int, "wr_starve").default_val(512);
  RAMULATOR_PARSE_PARAM(m_wr_burst, int, "wr_burst").default_val(128);
  RAMULATOR_PARSE_PARAM(m_dir_owns_rows, bool, "dir_owns_rows").default_val(true);
  RAMULATOR_PARSE_PARAM(m_lane_idle, int, "lane_idle").default_val(0);
  RAMULATOR_PARSE_PARAM(m_lane_avoid_main, int, "lane_avoid_main").default_val(0);
  RAMULATOR_PARSE_PARAM(m_alternate, bool, "alternate").default_val(true);
  RAMULATOR_PARSE_PARAM(m_age_top, bool, "age_top").default_val(false);
  RAMULATOR_PARSE_PARAM(m_age_scope, int, "age_scope").default_val(0);
  if (m_age_scope < 0 || m_age_scope > 2) throw std::runtime_error(std::string(model_name()) + ": age_scope is 0..2");
  if (m_hit_lag < 0) throw std::runtime_error(std::string(model_name()) + ": hit_lag must be >= 0");
  if (m_close_lag < 0) throw std::runtime_error(std::string(model_name()) + ": close_lag must be >= 0");
  if (m_ap_row_lag < 0) throw std::runtime_error(std::string(model_name()) + ": ap_row_lag must be >= 0");
  if (m_dir_batch_max < 0 || m_dir_batch_max > 255) throw std::runtime_error(std::string(model_name()) + ": dir_batch_max is 0..255");
  if (m_lane_idle < 0 || m_lane_idle > 2) throw std::runtime_error(std::string(model_name()) + ": lane_idle is 0..2");
  m_la_short = m_pick_la > 0 ? m_pick_la - 1 : 0;
  const int np = 2 * m_num_banks;
  m_req.assign(np, false);
  m_cls.assign(np, CL_NONE);
  m_aged.assign(np, false);
  m_stale.assign(np, false);
}

void BankPickController::setup(IFrontEnd* frontend, IMemorySystem* memory_system) {
  McPlaneController::setup(frontend, memory_system);
  m_stats.add("sku_main_col", s_main_col);
  m_stats.add("sku_main_row", s_main_row);
  m_stats.add("sku_lane_alone", s_lane_alone);
  m_stats.add("sku_lane_holds", s_lane_holds);
  m_stats.add("sku_ap_cols", s_ap_cols);
  m_stats.add("sku_ap_seq_holds", s_ap_seq_holds);
  m_stats.add("sku_to_pre", s_to_pre);
  m_stats.add("sku_dir_flips", s_dir_flips);
  m_stats.add("sku_dir_flips_fire", s_dir_flips_fire);
  m_stats.add("sku_dir_flips_drain", s_dir_flips_drain);
  m_stats.add("sku_dir_flips_cap", s_dir_flips_cap);
  m_stats.add("sku_zero_col_turns", s_zero_col_turns);
  m_stats.add("sku_rd_turns", s_rd_turns);
  m_stats.add("sku_wr_turns", s_wr_turns);
  m_stats.add("sku_win_holds", s_win_holds);
  m_stats.add("sku_rank_ok_holds", s_rank_ok_holds);
  m_stats.add("sku_stale_picks", s_stale_picks);
  m_stats.add("sku_hint_picks", s_hint_picks);
  m_stats.add("sku_spec_loads", s_spec_loads);
  m_stats.add("sku_empty_slots", s_empty_slots);
  m_stats.add("sku_rd_hold_slots", s_hold_slots[0]);
  m_stats.add("sku_wr_hold_slots", s_hold_slots[1]);
  m_stats.add("sku_rd_cols", s_cols[0]);
  m_stats.add("sku_wr_cols", s_cols[1]);
  m_stats.add("sku_rd_rows", s_rows[0]);
  m_stats.add("sku_wr_rows", s_rows[1]);
  m_stats.add("sku_xdir_cols", s_xdir_cols);
}

std::string BankPickController::dbg_scheduler() const {
  return " dir " + std::to_string(m_dir) + " batch " + std::to_string(m_batch) + " idle " + std::to_string(m_idle);
}

// ---- DECODE: next slot's request registers, from this slot's heads and timers ----
void BankPickController::decode(bool ref_pending, std::vector<bool>& req_nxt, std::vector<int>& cls_nxt) {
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
      // ... and the RTL's age_exceed lifts it (mc_cmd_arb_bank "aging lifts the courtesy"; MC-058: missing here
      // until 2026-12-25, so the first age pass under-priced the mask)
      const bool courtesy = !other_hit || h.starved || (m_dir_owns_rows && d == m_dir && !m_batch_done);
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

void BankPickController::schedule_slot(bool fire_allowed, bool ref_pending) {
  const int np = 2 * m_num_banks;
  const std::vector<int> row_at_start = m_bank_open_row;   // the registered row image the policy reads this slot
  m_store->build_heads(m_heads, m_oldest);
  // the issue FIFO (ret_mode 3): a read column waits for a return ticket, re-checked each slot
  if (!ret_col_room()) {
    for (int b = 0; b < m_num_banks; b++) {
      Head& h = m_heads[pair_of(b, false)];
      if (h.vld && h.is_col) { h.vld = false; s_ret_col_held++; }
    }
  }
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
  std::vector<bool> aged_nxt(np, false);
  for (int p = 0; p < np; p++) aged_nxt[p] = req_nxt[p] && m_heads[p].vld && m_heads[p].aged;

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
                       (!hint_is_col || hint_dir == cur || xdir_ok) &&
                       // REC_LOCK: a gated record's column hint does not outrank another pair's column request
                       !(hint_is_col && m_hint.weak && [&] {
                         for (int p = 0; p < np; p++) if (p != m_hint.pair && req_col_dir[p]) return true;
                         return false; }());

  // ---- FIRE: the winner against the live head and the live timers ----
  const Win W = m_win;
  bool class_ok = false, timers_live = false, timer_ok = false, la_ok = false;
  int live_cmd = -1;
  if (W.vld) {
    const Head& h = m_heads[W.pair];
    if (h.vld) {
      class_ok = (W.cls == CL_COL && h.is_col && !h.gated) || (W.cls == CL_ACT && h.cmd == m_cmd_act && !ref_pending) ||
                 (W.cls == CL_PRE && h.cmd == m_cmd_prepb);
    }
    if (class_ok) {
      live_cmd = h.cmd;
      timers_live = check_timing(h.cmd, h.it->addr_vec);
      if (timers_live && !ap_seq_ok(h.cmd, h.it->addr_vec, m_clk)) { timers_live = false; s_ap_seq_holds++; }
      timer_ok = timers_live && (h.cmd != m_cmd_act || rank_ok_registered(h.it->addr_vec));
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
  // the record lock's rule (mc_record_store.md section 5): no column of a record with a burst behind it carries
  // auto-precharge, under any page policy
  const bool w_rec_more = m_rec_lock && W.vld && m_heads[W.pair].vld && m_heads[W.pair].rec_more && !m_heads[W.pair].gated;
  const bool w_ap_policy = !w_rec_more && ap_policy(W.vld ? bank_of(W.pair) : -1, w_bsr, w_bempty, other_pair_hit);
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
  if (dbg()) {
    std::cout << "[bp] clk " << m_clk << " dir " << cur << " win " << (W.vld ? W.pair : -1) << "/" << (W.vld ? W.cls : -1)
              << " cls_ok " << class_ok << " tmr " << timer_ok << " fire " << dmd_fire << " cmd " << fired_cmd << " heads";
    for (int p = 0; p < np; p++) {
      const Head& hh = m_heads[p];
      if (hh.vld) std::cout << " " << p << (hh.is_col ? "c" : "r") << (hh.rec_more ? "+" : "") << (hh.behind_same_row ? "s" : "")
                            << (m_req[p] ? "R" : "");
    }
    std::cout << " rd " << m_read_buffer.size() << std::endl;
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
    else if (W.cls == CL_COL && w_bsr && w_hit && !m_heads[W.pair].gated && !w_ap_policy && m_t_ccd <= m_la_short && (!other_req || w_rec_more))
      spec = Win{true, W.pair, CL_COL};
  }

  // ---- SELECT: next slot's fresh pick ----
  // the record lock: a record with bursts behind it keeps the search at its pair
  // (mc_cmd_arb_bank w_lk_spec / w_win_lock_nxt: the record's own next burst, w_cmore -- not behind_same_row, which in
  // the CAM store counts any younger record on the row)
  const bool locked = w_rec_more && W.cls == CL_COL;
  const int rotor_eff = W.vld ? (locked ? W.pair : (W.pair + 1) % np) : m_rotor;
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
  // MC-058 age_top: an aged request of any class outranks every choice above (the 2026-10-25 form)
  std::vector<bool> aged_top(np, false);
  if (m_age_top) {
    for (int p = 0; p < np; p++) aged_top[p] = req_ok[p] && m_aged[p];
    if (any_of(aged_top)) { sel = &aged_top; src = SRC_ROW; }
  }
  int pick_pair = sel ? rr_pick_aged(*sel, rotor_eff, m_age_scope < 2 || src == SRC_CDIR || src == SRC_COL) : -1;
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
    lane_pick = rr_pick_aged(any_act ? act_set : pre_set, rotor_eff, m_age_scope == 0);
    // lane_avoid_main: next slot's main winner (held, speculated or picked) owns its bank; a lane command to it
    // would only clash, so take another candidate of the same class when there is one
    const int main_nxt = m_lane_avoid_main == 1 ? (W.vld ? W.pair : -1)
                       : hold_next || spec.vld ? (W.vld ? W.pair : -1) : (pick_vld ? pick_pair : -1);
    if (m_lane_avoid_main > 0 && lane_pick >= 0 && main_nxt >= 0 && bank_of(lane_pick) == bank_of(main_nxt)) {
      std::vector<bool>& set = any_act ? act_set : pre_set;
      std::vector<bool> alt = set;
      for (int p = 0; p < np; p++) if (alt[p] && bank_of(p) == bank_of(main_nxt)) alt[p] = false;
      if (any_of(alt)) lane_pick = rr_pick_aged(alt, rotor_eff, m_age_scope == 0);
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
                   (h.cmd != m_cmd_act || rank_ok_registered(h.it->addr_vec));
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
      note_act(m_clk, h.it->addr_vec);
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
    std::cout << " staged " << m_store->staged(0) << "/" << m_store->staged(1) << std::endl;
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
  if (m_row_fire_stale && dmd_fire && !fired_col) stale_nxt[fired_pair] = true;
  Win lane_nxt{};
  if (l_hold) {
    lane_nxt = L;
    if (lane_any_col_ok) stale_nxt[L.pair] = true;
  } else if (lane_pick >= 0) {
    lane_nxt = Win{true, lane_pick, m_cls[lane_pick]};
    stale_nxt[lane_pick] = true;
  }
  if (l_fire) stale_nxt[L.pair] = true;
  Win hint_reg = hint_nxt.vld ? hint_nxt : lane_hint;
  // r_hint_weak: the hinted pair's record has its same-id column gate shut (the store's head marks it)
  if (hint_reg.vld && m_rec_lock) hint_reg.weak = m_oldest[hint_reg.pair].vld && m_oldest[hint_reg.pair].gated;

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
        note_act(m_clk, h.it->addr_vec); m_bank_ap[fired_bank] = false; m_bank_act_clk[fired_bank] = m_clk;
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
    note_cmd(m_cmd_prepb, m_bank_open_av[m_to_bank], false);
    note_close(m_to_bank);
    m_bank_open_row[m_to_bank] = -1;
    m_slot_cmds.push_back(CmdEv{CL_PRE, m_to_bank, -1, false, true});
    s_to_pre++;
    if (dbg()) std::cout << "[sku]   timeout PRE bank " << m_to_bank << std::endl;
  }

  // ---- commit the registers ----
  m_req = req_nxt;
  m_cls = cls_nxt;
  m_aged = aged_nxt;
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
  if (dmd_fire || (m_read_buffer.size() + m_write_buffer.size() + m_store->staged(0) + m_store->staged(1)) == 0) {
    m_stuck = 0;
  } else if (++m_stuck > 4096) {
    std::string msg = std::string(model_name()) + ": no command for 4096 slots with requests queued at clk " + std::to_string(m_clk) +
                      " (dir " + std::to_string(m_dir) + " batch " + std::to_string(m_batch) + " idle " +
                      std::to_string(m_idle) + " last_was_row " + std::to_string(m_last_was_row) + " win " +
                      (m_win.vld ? std::to_string(m_win.pair) + cls_name(m_win.cls) : "-") + ") req:";
    for (int p = 0; p < np; p++) if (m_req[p]) msg += " p" + std::to_string(p) + cls_name(m_cls[p]) + (m_stale[p] ? "*" : "");
    msg += " heads:";
    for (int p = 0; p < np; p++) if (m_heads[p].vld) msg += " p" + std::to_string(p) + "(cmd " + std::to_string(m_heads[p].cmd) + ")";
    throw std::runtime_error(msg);
  }
}

}  // namespace Ramulator

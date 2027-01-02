#include "ramulator/controller/impl/mc_plane_controller.h"

#include <algorithm>
#include <iostream>
#include <stdexcept>

#include "ramulator/base/param.h"
#include "ramulator/controller/refresh/i_refresh_manager.h"
#include "ramulator/dram/dram_spec.h"

namespace Ramulator {

void McPlaneController::init() {
  init_base();
  RAMULATOR_PARSE_PARAM(m_slot_ticks, int, "slot_ticks").default_val(2);
  RAMULATOR_PARSE_PARAM(m_req_bank_timing, bool, "req_bank_timing").default_val(true);
  RAMULATOR_PARSE_PARAM(m_pick_la, int, "pick_la").default_val(2);
  RAMULATOR_PARSE_PARAM(m_rank_ok_lag, int, "rank_ok_lag").default_val(0);
  RAMULATOR_PARSE_PARAM(m_ap_seq, bool, "ap_seq").default_val(true);
  RAMULATOR_PARSE_PARAM(m_t_rp_ap_rd, int, "t_rp_ap_rd").default_val(-1);
  RAMULATOR_PARSE_PARAM(m_t_rp_ap_wr, int, "t_rp_ap_wr").default_val(-1);
  RAMULATOR_PARSE_PARAM(m_rfc_block, bool, "rfc_block").default_val(true);
  RAMULATOR_PARSE_PARAM(m_ref_drain_pb, bool, "ref_drain_pb").default_val(false);
  RAMULATOR_PARSE_PARAM(m_lane, int, "lane").default_val(3);
  RAMULATOR_PARSE_PARAM(m_lane_phys, bool, "lane_phys").default_val(false);
  RAMULATOR_PARSE_PARAM(m_close_on_drain, bool, "close_on_drain").default_val(true);
  RAMULATOR_PARSE_PARAM(m_page_close, bool, "page_close").default_val(false);
  RAMULATOR_PARSE_PARAM(m_ap_sibling_hold, bool, "ap_sibling_hold").default_val(false);
  RAMULATOR_PARSE_PARAM(m_ap_drain_armed, bool, "ap_drain_armed").default_val(false);
  RAMULATOR_PARSE_PARAM(m_drain_close_armed, bool, "drain_close_armed").default_val(false);
  RAMULATOR_PARSE_PARAM(m_open_drain_arm, bool, "open_drain_arm").default_val(false);
  RAMULATOR_PARSE_PARAM(m_page_mode, int, "page_mode").default_val(4);
  RAMULATOR_PARSE_PARAM(m_tr_init, int, "tr_init").default_val(2);
  RAMULATOR_PARSE_PARAM(m_drain_arm_max_cols, int, "drain_arm_max_cols").default_val(8);
  RAMULATOR_PARSE_PARAM(m_pred_cmd_reg, bool, "pred_cmd_reg").default_val(true);
  RAMULATOR_PARSE_PARAM(m_ret_mode, int, "ret_mode").default_val(0);
  RAMULATOR_PARSE_PARAM(m_ret_depth, int, "ret_depth").default_val(32);
  RAMULATOR_PARSE_PARAM(m_ret_lat, int, "ret_lat").default_val(11);
  RAMULATOR_PARSE_PARAM(m_ret_drain, int, "ret_drain").default_val(0);
  RAMULATOR_PARSE_PARAM(m_debug, bool, "debug").default_val(false);
  RAMULATOR_PARSE_PARAM(m_debug_from, int, "debug_from").default_val(0);
  RAMULATOR_PARSE_PARAM(m_debug_to, int, "debug_to").default_val(0);
  RAMULATOR_PARSE_PARAM(m_cmd_log_path, std::string, "cmd_log").default_val("");
  if (m_slot_ticks < 1) throw std::runtime_error(std::string(model_name()) + ": slot_ticks must be >= 1");
  if (m_pick_la < 0) throw std::runtime_error(std::string(model_name()) + ": pick_la must be >= 0");
  if (m_rank_ok_lag < 0) throw std::runtime_error(std::string(model_name()) + ": rank_ok_lag must be >= 0");
  if (m_lane < 0 || m_lane > 3) throw std::runtime_error(std::string(model_name()) + ": lane must be 0..3");
  if (m_page_mode < 0 || m_page_mode > 4) throw std::runtime_error(std::string(model_name()) + ": page_mode is 0..4");
  if (m_tr_init < 0 || m_tr_init > 255) throw std::runtime_error(std::string(model_name()) + ": tr_init is 0..255");
  if (m_ret_mode < 0 || m_ret_mode > 3) throw std::runtime_error(std::string(model_name()) + ": ret_mode is 0..3");
  if (m_ret_depth < 1) throw std::runtime_error(std::string(model_name()) + ": ret_depth must be >= 1");
  if (m_ret_lat < 1) throw std::runtime_error(std::string(model_name()) + ": ret_lat must be >= 1");
  if (m_ret_drain < 0) throw std::runtime_error(std::string(model_name()) + ": ret_drain must be >= 0");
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
  if (!m_cmd_log_path.empty()) {
    m_cmd_log.open(m_cmd_log_path);
    if (!m_cmd_log) throw std::runtime_error(std::string(model_name()) + ": cannot open cmd_log " + m_cmd_log_path);
    m_cmd_names.assign(spec.commands.size(), "");
    for (const auto& kv : spec.commands) m_cmd_names[kv.second] = kv.first;
  }
  m_num_banks = static_cast<int>(m_device.m_bank_nodes.size());
  // the host's MC-cycle hop timers from the preset's CK values (ceil, as the host derives them)
  auto mc = [&](int ck) { return (ck + m_slot_ticks - 1) / m_slot_ticks; };
  const int nBL = spec.get_timing_value("nBL");
  m_t_rcd = mc(spec.get_timing_value("nRCD"));
  m_t_rp = mc(spec.get_timing_value("nRP"));
  m_t_wr = mc(spec.get_timing_value("nCWL") + nBL + spec.get_timing_value("nWR"));
  // DDR2 counts the read-to-precharge from the end of the burst (nBL + nRTP - 2); DDR4 counts it from the column
  // command, which is the device's own Bank constraint (ddr4.py: RD -> PREpb = nRTP), so the term is the plain nRTP there
  const bool ddr2_rtp = spec.has_timing("nCCD") && !spec.has_timing("nCCDL");   // DDR2 / DDR2_BL8 (single nCCD, no bank groups)
  const int rtp_ck = ddr2_rtp ? nBL + spec.get_timing_value("nRTP") - 2 : spec.get_timing_value("nRTP");
  m_t_rtp = mc(rtp_ck);
  // the column-to-column hop the pick's lookahead reads is a same-bank, same-group pair: tCCD_L where the device has bank
  // groups, the single tCCD where it has not
  m_t_ccd = mc(spec.has_timing("nCCDL") ? spec.get_timing_value("nCCDL") : spec.get_timing_value("nCCD"));
  // the bank timer's self-close counters (ap_seq), as the host derives them on the SKU's fixed phases: columns on
  // phase 0, row commands on row_phase (1 with the lane on, 0 without), so a column -> row-phase hop of n CK is
  // ceil((n - row) / slot) MC cycles and a row -> row hop ceil(n / slot). m_t_wr / m_t_rtp above keep the plain
  // slot rounding the hint timers were measured with (MC-021); at the SKU's point only tWR differs (3 against 4)
  const int row_ck = (m_lane != 0 && m_slot_ticks >= 2) ? 1 : 0;
  auto hop = [&](int n_ck, int d_ck) { return std::max(1, (std::max(0, n_ck - d_ck) + m_slot_ticks - 1) / m_slot_ticks); };
  m_seq_t_ras = hop(spec.get_timing_value("nRAS"), 0);
  m_seq_t_rtp = hop(rtp_ck, row_ck);
  m_seq_t_wr = hop(spec.get_timing_value("nCWL") + nBL + spec.get_timing_value("nWR"), row_ck);
  m_t_rfc_mc = hop(spec.get_timing_value("nRFC"), 0);
  if (m_t_rp_ap_rd < 0) m_t_rp_ap_rd = m_t_rp;
  if (m_t_rp_ap_wr < 0) m_t_rp_ap_wr = m_t_rp;
  if (spec.has_timing("nRRDL")) {
    m_nRRD_S = spec.get_timing_value("nRRDS");
    m_nRRD_L = spec.get_timing_value("nRRDL");
  } else {
    m_nRRD_S = m_nRRD_L = spec.get_timing_value("nRRD");
  }
  m_bg_level = spec.has_level("BankGroup") ? spec.get_level_id("BankGroup") : -1;
  m_nFAW = spec.get_timing_value("nFAW");
  const int np = 2 * m_num_banks;
  m_heads.assign(np, Head{});
  m_oldest.assign(np, Head{});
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

void McPlaneController::setup(IFrontEnd* frontend, IMemorySystem* memory_system) {
  setup_base(frontend, memory_system);
  m_stats.add("sku_slots", s_slots);
  m_stats.add("sku_main_maint", s_main_maint);
  m_stats.add("sku_lane_act", s_lane_act);
  m_stats.add("sku_lane_pre", s_lane_pre);
  m_stats.add("sku_lane_dropped", s_lane_dropped);
  m_stats.add("sku_ref_pres", s_ref_pres);
  m_stats.add("sku_ref_lost", s_ref_lost);
  m_stats.add("sku_max_read_latency", s_max_read_latency);
  m_stats.add("sku_max_write_wait", s_max_write_wait);
  m_stats.add("sku_ret_refused", s_ret_refused);
  m_stats.add("sku_ret_col_held", s_ret_col_held);
  m_stats.add("sku_ret_max_wait", s_ret_max_wait);
  if (m_bg_level >= 0) {
    m_stats.add("sku_act_same_group", s_act_sg);
    m_stats.add("sku_act_diff_group", s_act_dg);
    m_stats.add("sku_col_same_group", s_col_sg);
    m_stats.add("sku_col_diff_group", s_col_dg);
    m_stats.add("sku_lane_act_same_group", s_lane_act_sg);
  }
  m_store->register_stats(m_stats);
}

bool McPlaneController::send(Request& req) {
  if (req.type_id != Request::Type::Read && req.type_id != Request::Type::Write) {
    throw std::runtime_error(std::string(model_name()) + " only accepts Read (0) and Write (1) requests");
  }
  m_addr_mapper->apply(req);
  req.addr_vec[0] = m_channel_id;
  req.final_command = m_device.m_spec->supported_requests[req.type_id];
  const bool ring = req.type_id == Request::Type::Read && (m_ret_mode == 1 || m_ret_mode == 2);
  // read before the store renames the request
  const int txn = mc_txn_of(req);
  const int axi_id = txn >= 0 ? mc_axi_id_of(req) : 0;
  const int beats = txn >= 0 ? mc_txn_beats_of(req) : 1;
  auto resv = ring && txn >= 0 ? m_ret_resv.find(txn) : m_ret_resv.end();
  const bool reserved = resv != m_ret_resv.end();
  if (ring && beats > m_ret_depth)
    throw std::runtime_error(std::string(model_name()) + ": a read burst of " + std::to_string(beats) +
                             " sub-reads cannot fit a return ring of ret_depth " + std::to_string(m_ret_depth));
  if (ring && !reserved && static_cast<int>(m_ret.size()) + m_ret_resv_total + beats > m_ret_depth) {
    s_ret_refused++;
    return false;
  }
  if (!m_store->offer(req, m_next_req_id)) return false;
  if (ring) {
    if (reserved) {
      m_ret_resv_total--;
      if (--resv->second == 0) m_ret_resv.erase(resv);
    } else if (beats > 1) {
      m_ret_resv.emplace(txn, beats - 1);
      m_ret_resv_total += beats - 1;
    }
    RetTicket t;
    t.seq = m_next_req_id;
    t.axi_id = axi_id;
    m_ret.push_back(t);
  }
  m_next_req_id++;
  if (req.type_id == Request::Type::Write) s_num_write_reqs++; else s_num_read_reqs++;
  return true;
}

void McPlaneController::tick() {
  tick_prologue();
  m_refresh->tick();
  const bool main_slot = (m_clk % m_slot_ticks) == 0;
  if (!main_slot) {
    fire_lane();
    return;
  }
  m_lane_pending = false;
  s_slots++;
  if (m_ret_mode != 0) ret_drain();
  m_store->slot_begin();
  if (dbg()) {
    std::cout << "[sku] clk " << m_clk << dbg_scheduler()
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
        note_cmd(m_cmd_prepb, m_bank_open_av[j], false);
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

// a PRE on the bank: every pair of it whose head reads as a column was hitting the row it closes
void McPlaneController::note_close(int bank) {
  for (int d = 0; d < 2; d++) {
    const int p = pair_of(bank, d);
    if (m_heads[p].vld && m_heads[p].is_col) m_pair_closed_clk[p] = m_clk;
  }
}

// the pick's auto-precharge decision for the column firing now (w_sel_ap): the runtime policy owns it in the
// static modes; otherwise the flat rule, or the exact close-on-drain term -- which in the hybrid applies on a
// drained queue only where the bank's history arms it (ap_conflict_only / drain_close_ok)
bool McPlaneController::ap_policy(int bank, bool bsr, bool bempty, bool other_hit) const {
  // mc_cmd_arb_bank w_win_ap_policy, term for term (the RTL's REC_LOCK drain_hold term is not modelled)
  const bool sib = m_ap_sibling_hold && (bsr || other_hit);
  const bool dok = bank >= 0 && m_drain_ok[bank];
  if (m_page_mode >= 1 && m_page_mode <= 3)   // ap_mode_en: the static modes own it
    return ((m_page_close || m_page_mode == 2) && !sib) ||
           (m_ap_drain_armed && m_close_on_drain && dok && !bsr && !other_hit);
  const bool conflict_only = m_page_mode == 4;
  return (m_page_close && !sib) ||
         (m_close_on_drain && !bsr && (!m_drain_close_armed || dok) && !(conflict_only && bempty && !dok));
}

// the policy's registers, once per slot: the drain-arm history from the issued command stream (one slot late
// with PRED_CMD_REG, as the bank-pick build's predictor reads it), the idle timers from the live stream and the
// registered open-row demand, and next slot's drain_close_ok and background-close request from this slot's registers
void McPlaneController::page_policy_slot(const std::vector<int>& row_at_start, const std::vector<bool>& ord_now) {
  const bool ton = timeout_on();
  const bool arm = arm_on();
  const std::vector<CmdEv>& view = m_pred_cmd_reg ? m_prev_cmds : m_slot_cmds;
  std::vector<bool> drain_ok_nxt(m_num_banks, false);
  bool to_req_nxt = false;
  int to_bank_nxt = 0;
  for (int b = m_num_banks - 1; b >= 0; b--) {
    drain_ok_nxt[b] = arm && pp_drain_arm[b] && !pp_keep_open[b];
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
    if (!arm) { pp_last_vld[b] = false; pp_drain_arm[b] = false; pp_row_cols[b] = 0; }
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
    if (!arm) pp_keep_open[b] = false;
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
// the same-group / other-group split of consecutive ACTs and of consecutive columns (bank-group devices only)
void McPlaneController::note_cmd(int cmd, const AddrVec_t& av, bool lane) {
  if (m_cmd_log.is_open()) {
    // physical clk (the CK the command is on the pins), the clk the device was told (the slot tick, for a lane command), the command, the address
    m_cmd_log << m_clk << ' ' << (lane && !m_lane_phys ? m_clk - (m_clk % m_slot_ticks) : m_clk) << ' ' << m_cmd_names[cmd];
    for (int v : av) m_cmd_log << ' ' << v;
    m_cmd_log << std::endl;
  }
  if (m_bg_level < 0) return;
  const int g = av[m_bg_level];
  if (cmd == m_cmd_act) {
    if (m_last_act_grp >= 0) {
      if (g == m_last_act_grp) { s_act_sg++; if (lane) s_lane_act_sg++; } else s_act_dg++;
    }
    m_last_act_grp = g;
  } else if (cmd == m_cmd_rd || cmd == m_cmd_wr || cmd == m_cmd_rda || cmd == m_cmd_wra) {
    if (m_last_col_grp >= 0) { if (g == m_last_col_grp) s_col_sg++; else s_col_dg++; }
    m_last_col_grp = g;
  }
}

void McPlaneController::fire_lane() {
  if (!m_lane_pending) return;
  m_lane_pending = false;
  const Clk_t slot_clk = m_clk - (m_clk % m_slot_ticks);
  if (!check_timing(m_lane_cmd, m_lane_addr) || !ap_seq_ok(m_lane_cmd, m_lane_addr, m_clk)) {
    s_lane_dropped++;
    return;
  }
  // the device is told the slot tick (the RTL's counters see the cycle, not the phase: the DDR2 presets carry the phase), or with
  // lane_phys the CK the command is on the pins -- the form a JEDEC-CK preset needs, where a lane command one phase late must
  // count from that phase (MC-066: at the slot tick tRAS / tRCD / tRRD at an exact slot multiple are one CK short on the pins)
  m_device.issue_command(m_lane_cmd, m_lane_addr, m_lane_phys ? m_clk : slot_clk);
  note_cmd(m_lane_cmd, m_lane_addr, true);
  if (dbg()) std::cout << "[sku] clk " << m_clk << " lane cmd " << m_lane_cmd << " bank " << m_device.get_flat_bank_id(m_lane_addr) << std::endl;
  if (m_lane_cmd == m_cmd_act) s_lane_act++; else s_lane_pre++;
}

// issue the request's current command; retire it if that was its last
void McPlaneController::issue(ReqBuffer::iterator it, ReqBuffer& buffer) {
  if (!it->is_stat_updated) update_request_stats(it);
  m_device.issue_command(it->command, it->addr_vec, m_clk);
  note_cmd(it->command, it->addr_vec, false);
  if (it->command == it->final_command) {
    if (it->type_id == Request::Type::Read) {
      const size_t lat = static_cast<size_t>(m_clk + m_device.m_spec->read_latency - it->arrive);
      if (lat > s_max_read_latency) s_max_read_latency = lat;
    } else if (it->type_id == Request::Type::Write) {
      const size_t wait = static_cast<size_t>(m_clk - it->arrive);
      if (wait > s_max_write_wait) s_max_write_wait = wait;
    }
    m_store->note_pop(it->type_id == Request::Type::Write ? 1 : 0, m_device.get_flat_bank_id(it->addr_vec), *it);
    const bool read = it->type_id == Request::Type::Read;
    const int64_t seq = it->id;
    retire_request(it, buffer);
    if (read && m_ret_mode != 0) {
      // the return path owns the read from here: take it back from Ramulator's pending list
      Request done = m_pending.back();
      m_pending.pop_back();
      RetTicket* t = nullptr;
      if (m_ret_mode == 3) {
        if (static_cast<int>(m_ret.size()) >= m_ret_depth)
          throw std::runtime_error(std::string(model_name()) + ": a read column issued with the return FIFO full");
        m_ret.emplace_back();
        t = &m_ret.back();
        t->seq = seq;
      } else {
        for (auto& e : m_ret) if (e.seq == seq) { t = &e; break; }
        if (!t) throw std::runtime_error(std::string(model_name()) + ": a read issued without its ring ticket");
      }
      t->issued = true;
      t->ready = m_clk + static_cast<Clk_t>(m_ret_lat) * m_slot_ticks;
      t->req = done;
    }
  }
}

// one ticket leaves on R per ret_drain MC cycles: the head (modes 1, 3), or the oldest ready read with no older
// read of its id still in the ring (mode 2)
void McPlaneController::ret_drain() {
  if (m_clk < m_ret_next_drain || m_ret.empty()) return;
  auto pick = m_ret.end();
  if (m_ret_mode == 2) {
    std::vector<int> seen;
    for (auto e = m_ret.begin(); e != m_ret.end(); ++e) {
      const bool older_same_id = std::find(seen.begin(), seen.end(), e->axi_id) != seen.end();
      if (!older_same_id && e->issued && e->ready <= m_clk) { pick = e; break; }
      seen.push_back(e->axi_id);
    }
  } else if (m_ret.front().issued && m_ret.front().ready <= m_clk) {
    pick = m_ret.begin();
  }
  if (pick == m_ret.end()) return;
  const size_t wait = static_cast<size_t>((m_clk - pick->ready) / m_slot_ticks);
  if (wait > s_ret_max_wait) s_ret_max_wait = wait;
  Request done = pick->req;
  done.depart = m_clk;
  s_read_latency += done.depart - done.arrive;   // the base's serve_completed_reads bookkeeping: R out, not the column
  m_ret.erase(pick);
  const int nbl = m_device.m_spec->get_timing_value("nBL");
  const int drain = m_ret_drain > 0 ? m_ret_drain : std::max(1, nbl / 2);
  m_ret_next_drain = m_clk + static_cast<Clk_t>(drain) * m_slot_ticks;
  if (done.callback) done.callback(done);
}

}  // namespace Ramulator

#include "ramulator/controller/impl/record_fifo_store.h"

#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>

#include "ramulator/dram/dram_spec.h"

namespace Ramulator {

RecordFifoStore::RecordFifoStore(McStoreEnv env, const RecordFifoStoreConfig& cfg) : McStore(std::move(env)), m_cfg(cfg) {
  auto need = [](bool ok, const char* what) {
    if (!ok) throw std::runtime_error(std::string("record FIFO store: ") + what);
  };
  need(m_cfg.rec_pool >= 1, "rec_pool must be >= 1");
  need(m_cfg.pair_depth >= 1, "pair_depth must be >= 1");
  need(m_cfg.scan_per_slot >= 0, "scan_per_slot must be >= 0");

  need(m_cfg.pair_lag >= 0 && m_cfg.admit_lag >= 0 && m_cfg.pool_gate_lag >= 0 && m_cfg.wr_fill_lag >= 0,
       "the lags must be >= 0");
  for (int d = 0; d < 2; d++) {
    m_slot_txn[d].assign(m_cfg.rec_pool, -1);
    m_pair[d].assign(m_env.num_banks, {});
  }
}

void RecordFifoStore::register_stats(Stats& stats) {
  stats.add("rec_moves", s_moves);
  stats.add("rec_guard_blocks", s_guard_blocks);
  stats.add("rec_sid_gated", s_sid_gated);
  stats.add("rec_col_gated", s_col_gated);
  stats.add("rec_gsoon", s_gsoon);
  stats.add("rec_pool_refused", s_pool_refused);
}

// entries of a log younger than the gate's lag: the host does not see them freed yet
int RecordFifoStore::hidden(const std::deque<Clk_t>& log) const {
  const Clk_t lag = static_cast<Clk_t>(m_cfg.pool_gate_lag) * m_env.slot_ticks;
  int n = 0;
  for (Clk_t t : log) {
    if (m_env.clk < t + lag) n++;
  }
  return n;
}

bool RecordFifoStore::offer(Request& req, int64_t id) {
  const int d = req.type_id == Request::Type::Write ? 1 : 0;
  const int txn = mc_txn_of(req);
  if (txn < 0) throw std::runtime_error("record FIFO store: the trace carries no AXI identity (<id> <txn> <beats>)");
  ReqBuffer& own = buffer(d);
  if (own.size() + m_staged[d].size() + static_cast<size_t>(hidden(m_beat_pops[d])) >= own.max_size) return false;
  const int bank = m_env.device.get_flat_bank_id(req.addr_vec);
  const int row = row_of(req);
  auto ts = m_txns[d].find(txn);
  // the burst's open record takes the beat if it is that record's bank and row; else the beat opens a new record
  // (the intake's page split: a burst that crosses a bank or row boundary is one record per piece)
  int key = -1;
  if (ts != m_txns[d].end() && ts->second.key >= 0) {
    const Rec& cur = m_recs[d].at(ts->second.key);
    if (cur.bank == bank && cur.row == row) key = cur.txn;
  }
  if (key < 0) {
    const int used = static_cast<int>(m_recs[d].size()) + hidden(m_rec_frees[d]);
    auto slot = std::find(m_slot_txn[d].begin(), m_slot_txn[d].end(), -1);
    if (used >= m_cfg.rec_pool || slot == m_slot_txn[d].end()) {
      s_pool_refused++;
      return false;
    }
    if (ts == m_txns[d].end()) {
      ts = m_txns[d].emplace(txn, Txn{mc_axi_id_of(req), mc_txn_beats_of(req), 0, -1}).first;
    } else {
      close_rec(d, ts->second.key);   // the burst moved on: its previous piece is complete
    }
    Rec r;
    r.txn = m_next_key++;
    r.axi_id = ts->second.axi_id;
    r.bank = bank;
    r.row = row;
    r.slot = static_cast<int>(slot - m_slot_txn[d].begin());
    *slot = r.txn;
    key = r.txn;
    ts->second.key = key;
    m_recs[d].emplace(key, r);
  }
  auto found = m_recs[d].find(key);
  found->second.accepted++;
  if (++ts->second.accepted == ts->second.beats) {
    m_txns[d].erase(ts);
    close_rec(d, key);
    found = m_recs[d].find(key);   // (close_rec never retires here: the beat just accepted is not popped)
  }
  req.arrive = m_env.clk;
  req.id = id;
  req.ingress_id = key;   // from here the beat names its record, not its burst
  m_staged[d].push_back({m_env.clk + static_cast<Clk_t>(m_cfg.admit_lag) * m_env.slot_ticks, req});
  if (m_env.dbg()) std::cout << "[rec] clk " << m_env.clk << " admit " << (d ? "wr" : "rd") << " txn " << txn << " bank "
                             << found->second.bank << " row " << found->second.row << std::endl;
  return true;
}

void RecordFifoStore::slot_begin() {
  if (m_cfg.stall_slots > 0 && (buffer(0).size() + buffer(1).size()) > 0 &&
      m_env.clk > m_last_pop + static_cast<Clk_t>(m_cfg.stall_slots) * m_env.slot_ticks) {
    throw std::runtime_error("record FIFO store: no beat retired for stall_slots slots with entries buffered (deadlock) at clk " +
                             std::to_string(m_env.clk));
  }
  const Clk_t keep = static_cast<Clk_t>(m_cfg.pool_gate_lag) * m_env.slot_ticks;
  for (int d = 0; d < 2; d++) {
    for (auto* log : {&m_rec_frees[d], &m_beat_pops[d]}) {
      while (!log->empty() && m_env.clk >= log->front() + keep) log->pop_front();
    }
    ReqBuffer& buf = buffer(d);
    while (!m_staged[d].empty() && m_staged[d].front().ready <= m_env.clk) {
      if (!buf.enqueue(m_staged[d].front().req)) {
        throw std::runtime_error("record FIFO store: a staged beat found no buffer slot (the admission reserved one)");
      }
      m_staged[d].pop_front();
    }
    move_one(d);
  }
}

// Stage 1 -> stage 2: one record per slot, round robin over the pool slots from the pointer.
void RecordFifoStore::move_one(int d) {
  const int n = m_cfg.rec_pool;
  const int tests = m_cfg.scan_per_slot > 0 ? std::min(m_cfg.scan_per_slot, n) : n;
  // a record may move once one of its beats has landed (it is in the buffer)
  std::vector<bool> landed(n, false);
  for (auto& b : buffer(d).buffer) {
    auto it = m_recs[d].find(mc_txn_of(b));
    if (it != m_recs[d].end()) landed[it->second.slot] = true;
  }
  bool guard_block = false;
  bool sid_block = false;
  if (m_cfg.cam) {
    // the CAM (pumice's record store): every landed record is a candidate of its bank at once, in age order
    std::vector<int> keys;
    for (int s = 0; s < n; s++) {
      const int txn = m_slot_txn[d][s];
      if (txn >= 0 && landed[s] && !m_recs[d].at(txn).in_pair) keys.push_back(txn);
    }
    std::sort(keys.begin(), keys.end());
    for (int txn : keys) {
      Rec& r = m_recs[d].at(txn);
      m_pair[d][r.bank].push_back(txn);
      r.in_pair = true;
      r.paired_clk = m_env.clk;
      s_moves++;
    }
    return;
  }
  for (int k = 0; k < tests; k++) {
    const int s = (m_ptr[d] + k) % n;
    const int txn = m_slot_txn[d][s];
    if (txn < 0 || !landed[s]) continue;
    Rec& r = m_recs[d].at(txn);
    if (r.in_pair) continue;
    std::deque<int>& pair = m_pair[d][r.bank];
    if (static_cast<int>(pair.size()) >= m_cfg.pair_depth) continue;
    if (d == 0 && m_cfg.sid_gate && sid_blocked(r)) {
      sid_block = true;
      continue;
    }
    if (m_cfg.guard && !pair.empty() && m_recs[d].at(pair.back()).row != r.row) {
      guard_block = true;
      continue;
    }
    pair.push_back(txn);
    r.in_pair = true;
    r.paired_clk = m_env.clk;
    m_ptr[d] = (s + 1) % n;
    s_moves++;
    if (m_env.dbg()) std::cout << "[rec] clk " << m_env.clk << " pair " << (d ? "wr" : "rd") << " txn " << txn << " bank " << r.bank
                               << " depth " << pair.size() << std::endl;
    break;
  }
  if (guard_block) s_guard_blocks++;
  if (sid_block) s_sid_gated++;
}

// the same-id entry gate: an older live read record of the same AXI id that is not already ahead of `r` in r's own
// pair (a pair issues in order, so queueing behind it there keeps AR order; anywhere else it could be overtaken)
bool RecordFifoStore::sid_blocked(const Rec& r) const {
  for (const auto& [key, o] : m_recs[0]) {
    if (key >= r.txn || o.axi_id != r.axi_id) continue;
    // at the column (sid_col): an older same-id record must be in a pair, any bank's; at the entry: in this pair
    if (m_cfg.sid_col ? !o.in_pair : !(o.in_pair && o.bank == r.bank)) return true;
  }
  return false;
}

bool RecordFifoStore::col_gated(const Rec& r) const {
  for (const auto& [key, o] : m_recs[0]) {
    if (key < r.txn && o.axi_id == r.axi_id) return true;
  }
  return false;
}

template <class FirstMap>
bool RecordFifoStore::gate_soon(const Rec& r, const FirstMap& first) const {
  const auto& meta = m_env.device.m_spec->command_meta;
  int ahead = 0;
  for (const auto& [key, o] : m_recs[0]) {
    if (key >= r.txn || o.axi_id != r.axi_id) continue;
    // an open record's count is not final: at least one burst more than it holds
    ahead += o.closed ? o.beats - o.done : o.accepted - o.done + 1;
    if (ahead > 2) return false;
    auto f = first.find(o.txn);
    if (f == first.end()) return false;
    auto it = f->second.first;
    if (!meta[m_env.device.get_preq_command(it->final_command, it->addr_vec, m_env.clk)].is_accessing) return false;
  }
  return ahead >= 1;
}

void RecordFifoStore::build_heads(std::vector<McHead>& heads, std::vector<McHead>& oldest) {
  std::fill(heads.begin(), heads.end(), McHead{});
  std::fill(oldest.begin(), oldest.end(), McHead{});
  const auto& meta = m_env.device.m_spec->command_meta;
  for (int d = 0; d < 2; d++) {
    ReqBuffer& buf = buffer(d);
    // each live record's first two landed beats, in landing order
    std::unordered_map<int, std::pair<ReqBuffer::iterator, int>> first;   // txn -> (first beat, beats seen)
    std::unordered_map<int, ReqBuffer::iterator> second;
    for (auto it = buf.begin(); it != buf.end(); ++it) {
      const int txn = mc_txn_of(*it);
      auto f = first.find(txn);
      if (f == first.end()) {
        first.emplace(txn, std::make_pair(it, 1));
      } else if (f->second.second++ == 1) {
        second.emplace(txn, it);
      }
    }
    for (int bank = 0; bank < m_env.num_banks; bank++) {
      const std::deque<int>& pair = m_pair[d][bank];
      if (pair.empty()) continue;
      // the head a record would show, if it can show one: its oldest landed beat, past the pair lag and the fill
      auto head_of = [&](size_t pos, McHead& h) -> bool {
        const Rec& r = m_recs[d].at(pair[pos]);
        if (m_env.clk < r.paired_clk + static_cast<Clk_t>(m_cfg.pair_lag) * m_env.slot_ticks) return false;
        auto f = first.find(r.txn);
        if (f == first.end()) return false;   // its next beat has not landed
        auto it = f->second.first;
        if (d == 1 && m_cfg.wr_fill_lag > 0 &&
            m_env.clk < it->arrive + static_cast<Clk_t>(m_cfg.admit_lag + m_cfg.wr_fill_lag) * m_env.slot_ticks) {
          return false;
        }
        h = McHead{};
        h.vld = true;
        h.it = it;
        h.buf = &buf;
        if (second.count(r.txn)) {
          h.behind_vld = true;
          h.behind_same_row = true;
        } else {
          // the CAM: a younger record of this bank and row anywhere; the pair: the record behind
          for (size_t q = pos + 1; q < pair.size() && (m_cfg.cam || q == pos + 1); q++) {
            const Rec& r2 = m_recs[d].at(pair[q]);
            if (!first.count(r2.txn)) continue;
            h.behind_vld = true;
            h.behind_same_row = h.behind_same_row || r2.row == r.row;
          }
        }
        h.rec_more = !r.closed || r.beats - r.done > 1;
        h.cmd = m_env.device.get_preq_command(it->final_command, it->addr_vec, m_env.clk);
        h.is_col = meta[h.cmd].is_accessing;
        return true;
      };
      McHead h;
      size_t pos = 0;
      if (m_cfg.cam) {
        // the row-hit lane (MC_LU_ROW_HIT): the oldest record of the bank on its open row, the column gate open
        bool got = false;
        for (size_t q = 0; q < pair.size() && !got; q++) {
          if (head_of(q, h) && h.is_col && !(d == 0 && m_cfg.sid_gate && m_cfg.sid_col && col_gated(m_recs[d].at(pair[q])))) {
            got = true;
            pos = q;
          }
        }
        if (!got && !head_of(0, h)) continue;
      } else if (!head_of(0, h)) {
        continue;   // the pair waits, in order
      }
      const Rec& r = m_recs[d].at(pair[pos]);
      const int p = mc_pair_of(bank, d);
      // a read record behind the same-id gate is marked whatever its command (the pick's weak hint, w_cok)
      if (d == 0 && m_cfg.sid_gate && m_cfg.sid_col && col_gated(r)) h.gated = true;
      oldest[p] = h;
      // the column gate (sid_col, pumice's COLOK): a read record issues no column while an older record of its
      // id is live; its ACT / PRE still go
      if (d == 0 && m_cfg.sid_gate && m_cfg.sid_col && h.is_col && col_gated(r)) {
        s_col_gated++;
        if (!(m_cfg.gsoon && gate_soon(r, first))) continue;
        s_gsoon++;
        h.gated = true;
      }
      heads[p] = h;
    }
  }
}

// a record's beat count is final once its burst has moved on or ended; it retires when all of them have issued
void RecordFifoStore::close_rec(int d, int key) {
  Rec& r = m_recs[d].at(key);
  r.closed = true;
  r.beats = r.accepted;
  if (r.done == r.beats) retire(d, key);
}

void RecordFifoStore::note_pop(int dir, int, const Request& req) {
  // the core's maintenance commands (refresh) retire through the same issue path and hold no record
  if (req.type_id != Request::Type::Read && req.type_id != Request::Type::Write) return;
  m_beat_pops[dir].push_back(m_env.clk);
  m_last_pop = m_env.clk;
  const int txn = mc_txn_of(req);
  auto it = m_recs[dir].find(txn);
  if (it == m_recs[dir].end()) throw std::runtime_error("record FIFO store: a pop of no live record");
  if (++it->second.done == it->second.beats && it->second.closed) retire(dir, txn);
}

void RecordFifoStore::retire(int d, int txn) {
  Rec& r = m_recs[d].at(txn);
  std::deque<int>& pair = m_pair[d][r.bank];
  auto pos = std::find(pair.begin(), pair.end(), txn);
  if (pos == pair.end()) throw std::runtime_error("record FIFO store: a record retired outside its pair");
  pair.erase(pos);
  m_slot_txn[d][r.slot] = -1;
  m_rec_frees[d].push_back(m_env.clk);
  m_recs[d].erase(txn);
}

}  // namespace Ramulator

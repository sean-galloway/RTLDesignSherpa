#include "ramulator/controller/impl/dir_fifo_store.h"

#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>

#include "ramulator/dram/dram_spec.h"

namespace Ramulator {

DirFifoStore::DirFifoStore(McStoreEnv env, const DirFifoStoreConfig& cfg) : McStore(std::move(env)), m_cfg(cfg) {
  auto need = [](bool ok, const char* what) {
    if (!ok) throw std::runtime_error(std::string("direction FIFO store: ") + what);
  };
  need(m_cfg.admit_lag >= 0, "admit_lag must be >= 0");
  need(m_cfg.pool_gate_lag >= 0, "pool_gate_lag must be >= 0");
  need(m_cfg.wr_fill_lag >= 0, "wr_fill_lag must be >= 0");
  need(m_cfg.lookahead >= 0, "lookahead must be >= 0");
  need(m_cfg.la_max >= 0, "la_max must be >= 0");
}

int DirFifoStore::pops_hidden(int d) const {
  int n = 0;
  for (Clk_t t : m_pops[d]) {
    if (m_env.clk < t + static_cast<Clk_t>(m_cfg.pool_gate_lag) * m_env.slot_ticks) n++;
  }
  return n;
}

// a write beat is schedulable once its data fill and the fill-done register are behind it, as in granite's store
bool DirFifoStore::filled(int d, const Request& r) const {
  if (d == 0 || m_cfg.wr_fill_lag == 0) return true;
  return m_env.clk >= r.arrive + static_cast<Clk_t>(m_cfg.admit_lag + m_cfg.wr_fill_lag) * m_env.slot_ticks;
}

void DirFifoStore::slot_begin() {
  const Clk_t keep = static_cast<Clk_t>(m_cfg.pool_gate_lag) * m_env.slot_ticks;
  for (int d = 0; d < 2; d++) {
    while (!m_pops[d].empty() && m_env.clk >= m_pops[d].front() + keep) m_pops[d].pop_front();
    ReqBuffer& buf = buffer(d);
    while (!m_staged[d].empty() && m_staged[d].front().ready <= m_env.clk) {
      if (!buf.enqueue(m_staged[d].front().req)) {
        throw std::runtime_error("direction FIFO store: a staged beat found no pool slot (the admission reserved one)");
      }
      m_staged[d].pop_front();
    }
  }
}

bool DirFifoStore::offer(Request& req, int64_t id) {
  const bool is_wr = req.type_id == Request::Type::Write;
  const int d = is_wr ? 1 : 0;
  ReqBuffer& own = buffer(d);
  if (own.size() + m_staged[d].size() + static_cast<size_t>(pops_hidden(d)) >= own.max_size) return false;
  req.arrive = m_env.clk;
  req.id = id;
  if (m_cfg.admit_lag > 0) {
    m_staged[d].push_back({m_env.clk + static_cast<Clk_t>(m_cfg.admit_lag) * m_env.slot_ticks, req});
  } else if (!own.enqueue(req)) {
    req.arrive = -1;
    return false;
  }
  if (m_env.dbg()) std::cout << "[apl] clk " << m_env.clk << " admit " << (is_wr ? "wr" : "rd") << " bank "
                             << m_env.device.get_flat_bank_id(req.addr_vec) << " row " << row_of(req) << std::endl;
  return true;
}

void DirFifoStore::note_pop(int dir, int, const Request& req) {
  // the core's refresh retires through the same issue path and holds no pool slot
  if (req.type_id != Request::Type::Read && req.type_id != Request::Type::Write) return;
  m_pops[dir].push_back(m_env.clk);
}

// The head of each direction FIFO, and with lookahead the row-only candidates behind it.
void DirFifoStore::build_heads(std::vector<McHead>& heads, std::vector<McHead>& oldest) {
  std::fill(heads.begin(), heads.end(), McHead{});
  std::fill(oldest.begin(), oldest.end(), McHead{});
  const auto& meta = m_env.device.m_spec->command_meta;
  for (int d = 0; d < 2; d++) {
    ReqBuffer& buf = buffer(d);
    auto it = buf.begin();
    if (it == buf.end() || !filled(d, *it)) continue;   // the queue is in order: an unfilled head blocks it
    const int hb = m_env.device.get_flat_bank_id(it->addr_vec);
    McHead h;
    h.vld = true;
    h.it = it;
    h.buf = &buf;
    h.cmd = m_env.device.get_preq_command(it->final_command, it->addr_vec, m_env.clk);
    h.is_col = meta[h.cmd].is_accessing;
    auto nx = std::next(it);
    if (nx != buf.end() && m_env.device.get_flat_bank_id(nx->addr_vec) == hb) {
      h.behind_vld = true;
      h.behind_same_row = row_of(*nx) == row_of(*it);
    }
    heads[mc_pair_of(hb, d)] = h;
    oldest[mc_pair_of(hb, d)] = h;
    // the lookahead: a beat behind the head may prepare its bank (ACT or PRE, never a column) when no beat ahead
    // of it in the window is in that bank
    std::vector<bool> taken(m_env.num_banks, false);
    taken[hb] = true;
    int k = 0;
    int shown = 0;
    for (auto jt = nx; jt != buf.end() && k < m_cfg.lookahead && (m_cfg.la_max == 0 || shown < m_cfg.la_max); ++jt, ++k) {
      const int b = m_env.device.get_flat_bank_id(jt->addr_vec);
      if (taken[b]) continue;
      taken[b] = true;
      const int c = m_env.device.get_preq_command(jt->final_command, jt->addr_vec, m_env.clk);
      // a bank already open on this beat's row needs nothing; it takes the bank-prepare register's turn unless
      // la_skip_open (MC-051: the register skips beats whose row the bank already has open)
      if (meta[c].is_accessing) { if (!m_cfg.la_skip_open) shown++; continue; }
      McHead la;
      la.vld = true;
      la.it = jt;
      la.buf = &buf;
      la.cmd = c;
      la.is_col = false;
      heads[mc_pair_of(b, d)] = la;
      oldest[mc_pair_of(b, d)] = la;
      s_la_heads++;
      shown++;
    }
  }
}

}  // namespace Ramulator

#include "ramulator/controller/impl/bank_fifo_store.h"

#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>

#include "ramulator/dram/dram_spec.h"

namespace Ramulator {

BankFifoStore::BankFifoStore(McStoreEnv env, const BankFifoStoreConfig& cfg) : McStore(std::move(env)), m_cfg(cfg) {
  auto need = [](bool ok, const char* what) {
    if (!ok) throw std::runtime_error(std::string("bank FIFO store: ") + what);
  };
  need(m_cfg.peek_depth >= 1, "peek_depth must be >= 1");
  need(m_cfg.admit_lag >= 0, "admit_lag must be >= 0");
  need(m_cfg.behind_lag >= 0, "behind_lag must be >= 0");
  need(m_cfg.pool_gate_lag >= 0 && m_cfg.cap_gate_lag >= 0, "pool_gate_lag / cap_gate_lag must be >= 0");
  need(m_cfg.wr_fill_lag >= 0, "wr_fill_lag must be >= 0");
  need(m_cfg.num_queues >= 0 && m_cfg.num_queues <= m_env.num_banks, "num_queues must be 0..num_banks");
  need(!(m_cfg.num_queues > 0 && m_cfg.peek_depth > 1), "num_queues and peek_depth > 1 are not modelled together");
  need(m_cfg.age_thresh >= 1 && m_cfg.age_thresh <= 255, "age_thresh must be 1..255 (0 is HAS_AGE off: has_age false)");
  need(m_cfg.starve_thresh >= -1 && m_cfg.starve_thresh <= 255, "starve_thresh must be -1..255");
  m_wait_key.assign(2 * m_env.num_banks, -1);
  m_wait.assign(2 * m_env.num_banks, 0);
}

// The pool writer rule (mc_bank_fifo_store w_new_age): 0 into an empty pool, else one above the largest live age.
// The model lands beats at slot_begin and retires them in the schedule after it, so a retirement of the slot before
// is already in the ages (the RTL's same-cycle term gives the same rank).
void BankFifoStore::age_stamp(int dir, const Request& req) {
  if (!m_cfg.has_age) return;
  int young = -1;
  for (const auto& kv : m_age) young = std::max(young, kv.second);
  m_age[age_key(dir, req.id)] = young + 1;
}

// One column issued: the entry leaves, and every live age steps toward 0 (w_age_dec on every queue).
void BankFifoStore::age_retire(int dir, const Request& req) {
  if (!m_cfg.has_age) return;
  if (m_age.erase(age_key(dir, req.id)) == 0) return;   // not a store entry (a refresh retiring through the issue path)
  for (auto& kv : m_age) if (kv.second > 0) kv.second--;
}

int BankFifoStore::pops_hidden(int d, int lag_slots, int bank) const {
  int n = 0;
  for (const auto& pc : m_pops[d]) {
    if (m_env.clk < pc.first + static_cast<Clk_t>(lag_slots) * m_env.slot_ticks && (bank < 0 || pc.second == bank)) n++;
  }
  return n;
}

void BankFifoStore::prune_pops() {
  const Clk_t keep = static_cast<Clk_t>(std::max(m_cfg.pool_gate_lag, m_cfg.cap_gate_lag)) * m_env.slot_ticks;
  for (int d = 0; d < 2; d++) {
    while (!m_pops[d].empty() && m_env.clk >= m_pops[d].front().first + keep) m_pops[d].pop_front();
  }
}

void BankFifoStore::slot_begin() {
  prune_pops();
  for (int d = 0; d < 2; d++) {
    ReqBuffer& buf = buffer(d);
    while (!m_staged[d].empty() && m_staged[d].front().ready <= m_env.clk) {
      if (!buf.enqueue(m_staged[d].front().req)) {
        throw std::runtime_error("bank FIFO store: a staged beat found no pool slot (the admission reserved one)");
      }
      age_stamp(d, m_staged[d].front().req);
      m_staged[d].pop_front();
    }
  }
}

// Admission (the AXI intakes): the request lands in its direction's pool if there is room, and --
// BANK_CAP_MIXED -- not while its bank queue already holds bank_cap_mixed entries with the other
// direction holding any. The RTL applies that cap when it takes the AW / AR, i.e. once per AXI
// BURST, and the burst's remaining beats then enter as the pool has room; the trace carries beats,
// so a beat contiguous with the last one admitted in its direction (the same burst) is exempt and
// the cap falls on the first beat of a new burst. No write coalescing and no read forwarding: the
// board does neither (the controller this inherits from does both, and a wrapped walk trips them),
// so this is the base's send without those two paths.
bool BankFifoStore::offer(Request& req, int64_t id) {
  const bool is_wr = req.type_id == Request::Type::Write;
  ReqBuffer& own = buffer(is_wr ? 1 : 0);
  ReqBuffer& other = buffer(is_wr ? 0 : 1);
  const int d = is_wr ? 1 : 0;
  const bool continues_burst = m_last_admitted[d] >= 0 && req.addr == m_last_admitted[d] + m_env.device.m_spec->get_tx_bytes();
  const int od = 1 - d;
  const size_t other_held = other.size() + m_staged[od].size();
  if (m_cfg.bank_cap_mixed > 0 && other_held > 0 && (m_cfg.cap_per_beat || !continues_burst)) {
    const int bank = m_env.device.get_flat_bank_id(req.addr_vec);
    int n = 0;
    for (auto& r : own.buffer) {
      if (m_env.device.get_flat_bank_id(r.addr_vec) == bank) n++;
    }
    for (auto& st : m_staged[d]) {
      if (m_env.device.get_flat_bank_id(st.req.addr_vec) == bank) n++;
    }
    n += pops_hidden(d, m_cfg.cap_gate_lag, bank);
    if (n >= m_cfg.bank_cap_mixed) {
      s_cap_refused++;
      return false;
    }
  }
  if (own.size() + m_staged[d].size() + static_cast<size_t>(pops_hidden(d, m_cfg.pool_gate_lag)) >= own.max_size) {
    return false;
  }
  if (m_cfg.num_queues > 0) {
    // the queue tags: a bank is bound while its queue holds an entry (in the pool or staged into it) and for
    // cap_gate_lag slots after the pop that emptied it
    const int bank = m_env.device.get_flat_bank_id(req.addr_vec);
    std::vector<bool> bound(m_env.num_banks, false);
    for (auto& r : own.buffer) bound.at(m_env.device.get_flat_bank_id(r.addr_vec)) = true;
    for (auto& st : m_staged[d]) bound.at(m_env.device.get_flat_bank_id(st.req.addr_vec)) = true;
    for (auto& pc : m_pops[d]) {
      // a pop with no bank (a refresh retiring through the issue path, mc_store.h) frees no queue
      if (pc.second >= 0 && pc.second < m_env.num_banks &&
          m_env.clk < pc.first + static_cast<Clk_t>(m_cfg.cap_gate_lag) * m_env.slot_ticks) bound[pc.second] = true;
    }
    if (!bound.at(bank) && std::count(bound.begin(), bound.end(), true) >= m_cfg.num_queues) {
      s_q_refused++;
      return false;
    }
  }
  const int axi_id = mc_axi_id_of(req);
  req.arrive = m_env.clk;
  req.id = id;
  if (!is_wr && m_cfg.sid_gate && !m_cfg.ar_gate) {
    if (axi_id < 0) throw std::runtime_error("bank FIFO store: sid_gate needs the AXI identity in the trace (axi_ids)");
    m_axi[id] = axi_id;
  }
  if (m_cfg.admit_lag > 0) {
    m_staged[d].push_back({m_env.clk + static_cast<Clk_t>(m_cfg.admit_lag) * m_env.slot_ticks, req});
  } else if (!own.enqueue(req)) {
    req.arrive = -1;
    return false;
  } else {
    age_stamp(d, req);
  }
  m_last_admitted[d] = req.addr;
  if (m_env.dbg()) std::cout << "[sku] clk " << m_env.clk << " admit " << (is_wr ? "wr" : "rd") << " bank " << m_env.device.get_flat_bank_id(req.addr_vec)
                       << " row " << row_of(req) << (m_cfg.admit_lag > 0 ? " staged" : "") << std::endl;
  return true;
}

// One head per (direction, bank).
void BankFifoStore::build_heads(std::vector<McHead>& heads, std::vector<McHead>& oldest) {
  std::fill(heads.begin(), heads.end(), McHead{});
  std::fill(oldest.begin(), oldest.end(), McHead{});
  const auto& meta = m_env.device.m_spec->command_meta;
  for (int d = 0; d < 2; d++) {
    ReqBuffer& buf = buffer(d);
    // pass 1: the strict FIFO head and the entry behind it, in arrival order
    std::vector<int> depth(m_env.num_banks, 0);
    std::vector<bool> unfilled(m_env.num_banks, false);
    for (auto it = buf.begin(); it != buf.end(); ++it) {
      const int bank = m_env.device.get_flat_bank_id(it->addr_vec);
      const int p = mc_pair_of(bank, d);
      McHead& h = oldest[p];
      if (unfilled[bank]) continue;
      if (!h.vld) {
        // a write beat is a head record only once its data fill and the fill-done register are behind it
        // (wr_fill_lag slots after it lands); until then its pair has no head -- the queue is in order
        if (d == 1 && m_cfg.wr_fill_lag > 0 &&
            m_env.clk < it->arrive + static_cast<Clk_t>(m_cfg.admit_lag + m_cfg.wr_fill_lag) * m_env.slot_ticks) {
          unfilled[bank] = true;
          continue;
        }
        h.vld = true;
        h.it = it;
        h.buf = &buf;
      } else if (depth[bank] == 1) {
        // the entry behind counts once it is schedulable (behind_lag slots after it lands); a later one landed later
        const Clk_t seen = it->arrive + static_cast<Clk_t>(m_cfg.admit_lag + m_cfg.behind_lag) * m_env.slot_ticks;
        if (m_cfg.behind_lag == 0 || m_env.clk >= seen) {
          h.behind_vld = true;
          h.behind_same_row = row_of(*it) == row_of(*h.it);
        }
      }
      depth[bank]++;
    }
    for (int bank = 0; bank < m_env.num_banks; bank++) {
      const int p = mc_pair_of(bank, d);
      McHead& h = oldest[p];
      if (!h.vld) continue;
      h.cmd = m_env.device.get_preq_command(h.it->final_command, h.it->addr_vec, m_env.clk);
      h.is_col = meta[h.cmd].is_accessing;
      heads[p] = h;
    }
    // the same-id gate (reads): an older read of the head's AXI id in another bank's queue holds its column
    if (d == 0 && (m_cfg.sid_gate || m_cfg.ar_gate)) {
      for (int bank = 0; bank < m_env.num_banks; bank++) {
        McHead& h = heads[mc_pair_of(bank, false)];
        if (!h.vld) continue;
        const int hid = m_cfg.ar_gate ? 0 : m_axi.at(h.it->id);
        for (auto it = buf.begin(); it != buf.end(); ++it) {
          if (it->id >= h.it->id || m_env.device.get_flat_bank_id(it->addr_vec) == bank) continue;
          if (m_cfg.ar_gate || m_axi.at(it->id) == hid) {
            h.gated = true;
            oldest[mc_pair_of(bank, false)].gated = true;
            if (m_cfg.ar_hide) {
              h.vld = false;
              oldest[mc_pair_of(bank, false)].vld = false;
            }
            s_sid_gated++;
            break;
          }
        }
      }
    }
    // pass 2 (peek_depth > 1): a bank whose head is a row conflict offers the
    // oldest row hit among its first peek_depth entries, if no older entry in
    // that window carries the same address.
    if (m_cfg.peek_depth > 1) {
      std::vector<int> seen(m_env.num_banks, 0);
      std::vector<bool> done(m_env.num_banks, false);
      for (auto it = buf.begin(); it != buf.end(); ++it) {
        const int bank = m_env.device.get_flat_bank_id(it->addr_vec);
        const int p = mc_pair_of(bank, d);
        seen[bank]++;
        if (seen[bank] == 1 || seen[bank] > m_cfg.peek_depth || done[bank]) continue;
        McHead& head = heads[p];
        if (!meta[head.cmd].is_closing) {
          done[bank] = true;  // a hit, or an ACT on a closed bank: nothing behind it is a hit
          continue;
        }
        const int c = m_env.device.get_preq_command(it->final_command, it->addr_vec, m_env.clk);
        if (!meta[c].is_accessing) continue;
        bool blocked = false;
        int k = 0;
        for (auto jt = buf.begin(); jt != it && k < m_cfg.peek_depth; ++jt) {
          if (m_env.device.get_flat_bank_id(jt->addr_vec) != bank) continue;
          k++;
          if (jt->addr == it->addr) { blocked = true; break; }
        }
        if (blocked) continue;
        McHead sub = head;
        sub.it = it;
        sub.cmd = c;
        sub.is_col = true;
        sub.behind_vld = true;
        sub.behind_same_row = false;
        heads[p] = sub;
        done[bank] = true;
      }
    }
  }
  // the age_exceed flag (has_age): the strict head at pool age 0, waited age_thresh - 1 slots there
  if (m_cfg.has_age) {
    for (int p = 0; p < 2 * m_env.num_banks; p++) {
      const McHead& o = oldest[p];
      const int64_t k = o.vld ? age_key(p & 1, o.it->id) : -1;
      const bool thr = o.vld && m_age.at(k) == 0;
      if (!thr || k != m_wait_key[p]) m_wait[p] = 0;
      else if (m_wait[p] < 255) m_wait[p]++;
      m_wait_key[p] = thr ? k : -1;
      const bool aged = thr && m_wait[p] >= m_cfg.age_thresh - 1;
      const bool starved = m_cfg.starve_thresh == 0 ? aged
                         : m_cfg.starve_thresh > 0 && thr && m_wait[p] >= m_cfg.starve_thresh - 1;
      oldest[p].aged = aged;
      oldest[p].starved = starved;
      if (heads[p].vld && heads[p].it == o.it) { heads[p].aged = aged; heads[p].starved = starved; }
      if (aged && heads[p].vld) s_aged_heads++;
    }
  }
}

}  // namespace Ramulator

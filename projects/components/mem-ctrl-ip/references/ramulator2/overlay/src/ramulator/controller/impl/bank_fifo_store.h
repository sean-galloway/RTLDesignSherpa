#ifndef RAMULATOR_CONTROLLER_IMPL_BANK_FIFO_STORE_H
#define RAMULATOR_CONTROLLER_IMPL_BANK_FIFO_STORE_H

#include <deque>
#include <unordered_map>
#include <utility>
#include <vector>

#include "ramulator/controller/impl/mc_store.h"

namespace Ramulator {

// The per-bank FIFO store (common-ip mc_bank_fifo_store: granite and gabbro).
//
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
//     the scheduler's. The head of each queue is the pick's candidate.
//     peek_depth > 1 lets a bank whose head is a row conflict offer the oldest
//     row hit among its first peek_depth entries instead (MC-016's model of a
//     real lookahead; 1 = the shipped strict FIFO).
//   * The entry behind a head (behind_lag, MC-023 item 4, off by default): the
//     store's behind_empty / behind_same_row count schedulable entries, one
//     slot after the landing; at 1, with ref_drain_pb, the hybrid's mixed cell
//     holds the RTL's modes (the post-refresh column the RTL leaves open).
struct BankFifoStoreConfig {
  int bank_cap_mixed = 6;
  bool cap_per_beat = true;   // the cap on every beat (the store's push check w_rd_cap_ok / w_wr_cap_ok), not once per AXI burst
  int admit_lag = 1;          // MC cycles from a beat's ACCEPTANCE to its landing in its bank queue (the hold -> FIFO push). The gates the host
                              //   waits on are separate (MC-021 step 7, 2026-11-19): a pool slot a pop freed is offered pool_gate_lag slots after
                              //   the pop, bank-cap room cap_gate_lag slots after; measured on the proxy, pool path fire -> landing 3 (2 + 1), cap
                              //   path 2 (1 + 1), and the one slot between them is what let the model's reads take the bus back from a write
                              //   turn whose first ACT came one slot late (close_page mixed_bl8: the model held to the 255 cap, the RTL turns at 16)
  int behind_lag = 0;         // MC-023 item 4: slots after a beat LANDS before the head record sees it behind the head (behind_empty /
                              //   behind_same_row count only schedulable entries; the proxy, 2026-11-25: pushed at t, in r_rq_cnt at t + 1,
                              //   behind the head at t + 2, so one slot past the landing). 0 = seen the slot it lands (the model before)
  int pool_gate_lag = 2;      // slots after a pop before the freed pool slot is offered to the host (the pool valid clears two registers later)
  int cap_gate_lag = 1;       // slots after a pop before the bank queue count the cap reads shows it
  int wr_fill_lag = 2;        // slots after a WRITE beat lands in its bank queue before it is a head record: the store's write record needs the
                              //   entry's data fill and the fill-done register (h.vld = has0 && r_wr_fdone), the read record only the queue
                              //   (measured: a beat entering an empty write queue is the pick's request 3 cycles after the queue count shows
                              //   it, a read beat 1; memory-controllers MC-021 step 6, 2026-11-19). It binds where a bank's queue runs empty
                              //   between bursts -- the close-page interleaved cells -- and sets the new bank's phase against the others'
  int peek_depth = 1;
  // MC-051 (the Micro Architect, 2026-12-24): aplite's tag-bound bank queues. num_queues > 0 = that many queues per
  //   direction in place of one per bank: each carries a bank tag, an empty queue binds to the next bank offered, a
  //   beat for a bound bank joins its queue, a beat for another bank is refused (the beats behind it wait in order)
  //   until a queue empties; a queue a pop emptied frees its tag cap_gate_lag slots later (the registered count). The
  //   pool is shared, so one bank may hold every entry. 0 = one queue per bank (granite).
  int num_queues = 0;
  // the read same-id gate at the column (needs the AXI identity in the trace): a read head whose AXI id has an older
  //   read in another queue is shown gated (ACT / PRE free, no column), so same-id reads issue in AR order and the
  //   return path may release in issue order (ret_mode 3, aplite's plain read FIFO)
  bool sid_gate = false;
};

class BankFifoStore final : public McStore {
 public:
  BankFifoStore(McStoreEnv env, const BankFifoStoreConfig& cfg);

  bool offer(Request& req, int64_t id) override;
  void slot_begin() override;
  size_t staged(int dir) const override { return m_staged[dir].size(); }
  void build_heads(std::vector<McHead>& heads, std::vector<McHead>& oldest) override;
  void note_pop(int dir, int bank, const Request& req) override {
    m_pops[dir].push_back({m_env.clk, bank});
    if (dir == 0) m_axi.erase(req.id);
  }
  void register_stats(Stats& stats) override {
    stats.add("sku_cap_refused", s_cap_refused);
    stats.add("sku_q_refused", s_q_refused);
    stats.add("sku_sid_gated", s_sid_gated);
  }

 private:
  BankFifoStoreConfig m_cfg;
  size_t s_cap_refused = 0;
  size_t s_q_refused = 0;    // offers refused because every queue of the direction is bound to another bank
  size_t s_sid_gated = 0;    // slots x read heads shown gated by the same-id gate
  std::unordered_map<int64_t, int> m_axi;   // a live read's AXI id by its sequence id (offer() overwrites req.id)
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
  int pops_hidden(int d, int lag_slots, int bank = -1) const;
  void prune_pops();
};

}  // namespace Ramulator

#endif  // RAMULATOR_CONTROLLER_IMPL_BANK_FIFO_STORE_H

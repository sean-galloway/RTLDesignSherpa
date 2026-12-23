#ifndef RAMULATOR_CONTROLLER_IMPL_DIR_FIFO_STORE_H
#define RAMULATOR_CONTROLLER_IMPL_DIR_FIFO_STORE_H

#include <deque>
#include <vector>

#include "ramulator/controller/impl/mc_store.h"

namespace Ramulator {

// The direction FIFO store: aplite, the DDR2 budget build (memory-controllers MC-051), modelled under MC-053
// step 3. No RTL exists yet; this is the storage plane MC-051 step 1 proposes, priced before any RTL.
//
//   * One in-order FIFO per direction, read_buffer_size / write_buffer_size beats deep (the pool). Only the
//     oldest beat of each direction is a head: the scheduler sees at most one read pair and one write pair,
//     so granite's BANK_PICK above it reduces to a read / write pick with the same timing gates.
//   * The entry behind the head (behind_vld / behind_same_row, which the page policy reads) is the next beat
//     of the same FIFO when it is in the head's bank; a next beat in another bank leaves behind_vld clear.
//   * lookahead > 0 (an option to price, not the baseline): the first lookahead beats behind the head may
//     show their bank's pair to the scheduler as a row-only candidate (an ACT or PRE, never a column), the
//     cheap bank-prepare a single queue can afford. A candidate's bank must differ from the head's and from
//     every beat ahead of it in the window, so no column ever passes an older one. la_max caps the candidates
//     per direction (1 = one bank-prepare register: the next burst's bank only).
//   * Admission timing is granite's (bank_fifo_store.h): admit_lag, pool_gate_lag, wr_fill_lag. No bank cap.
//   * Refresh retires through the core's issue path and frees no pool slot (granite's store counts it as a
//     read pop, a known quirk of that model; this one does not).
struct DirFifoStoreConfig {
  int admit_lag = 1;
  int pool_gate_lag = 2;
  int wr_fill_lag = 2;
  int lookahead = 0;
  int la_max = 0;   // the most candidates the lookahead shows per direction (0 = every bank in the window)
  bool la_skip_open = false;  // MC-051: a beat whose row is already open does not take a register's turn (the register
                              //   skips it by the bank's open-row image); false = it does (MC-053 step 3)
};

class DirFifoStore final : public McStore {
 public:
  DirFifoStore(McStoreEnv env, const DirFifoStoreConfig& cfg);

  bool offer(Request& req, int64_t id) override;
  void slot_begin() override;
  size_t staged(int dir) const override { return m_staged[dir].size(); }
  void build_heads(std::vector<McHead>& heads, std::vector<McHead>& oldest) override;
  void note_pop(int dir, int bank, const Request& req) override;
  void register_stats(Stats& stats) override { stats.add("sku_la_heads", s_la_heads); }

 private:
  DirFifoStoreConfig m_cfg;
  size_t s_la_heads = 0;   // slots in which a lookahead candidate was shown (summed over directions)
  struct Staged { Clk_t ready; Request req; };
  std::deque<Staged> m_staged[2];
  std::deque<Clk_t> m_pops[2];   // pool pops the host has not seen yet
  int pops_hidden(int d) const;
  bool filled(int d, const Request& r) const;
};

}  // namespace Ramulator

#endif  // RAMULATOR_CONTROLLER_IMPL_DIR_FIFO_STORE_H

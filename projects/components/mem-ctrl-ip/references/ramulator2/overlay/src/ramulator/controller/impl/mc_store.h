#ifndef RAMULATOR_CONTROLLER_IMPL_MC_STORE_H
#define RAMULATOR_CONTROLLER_IMPL_MC_STORE_H

#include <cstdint>
#include <functional>
#include <vector>

#include "ramulator/base/stats.h"
#include "ramulator/controller/controller_base.h"
#include "ramulator/dram/device.h"

namespace Ramulator {

// The storage plane of a mem-ctrl-ip controller model (memory-controllers MC-053).
//
// A store decides three things: whether a beat the host offers is accepted, when an accepted beat becomes
// schedulable, and which entry each (direction, bank) pair shows the scheduler as its head. It never picks a
// command and never reads a timer: those are the scheduler's and the core's (mc_plane_controller.h).
//
// The entries live in the controller's own read and write buffers, whose sizes are the store's pools.

// What the scheduler sees of one (direction, bank) pair.
struct McHead {
  bool vld = false;
  ReqBuffer::iterator it;
  ReqBuffer* buf = nullptr;
  int cmd = -1;
  bool is_col = false;
  bool behind_vld = false;
  bool behind_same_row = false;
  bool rec_more = false;   // a record store: the head's own record has bursts after this one (left > 1)
  bool gated = false;      // a record store's gate-soon head (mc_rec_rd_cam r_gsoon): its column may be REQUESTED, but
                           //   the fire and the record lock need the same-id gate open (mc_cmd_arb_bank w_cgs vs w_cok)
  bool starved = false;    // MC-058: the PRE courtesy lift (RTL: the same age_exceed flag; starve_thresh splits it)
  bool aged = false;       // the store's age_exceed (memory-controllers MC-058): the head is at pool age 0 and has waited
                           //   age_thresh - 1 slots there; the pick's aged-first refinement reads it
};

// The AXI identity a trace line may carry (TimedLoadStoreTrace, MC-053 step 2), as the frontend packs it into
// the Request: ingress_id = the burst's serial (kept for the request's life), id = axi_id * 512 + beats - 1. The
// store's offer() overwrites id with its sequence number, so mc_axi_id_of / mc_txn_beats_of are valid only in
// offer(), before that. -1 = the line carried none.
inline int mc_txn_of(const Request& r) {
  return r.ingress_id;
}
inline int mc_axi_id_of(const Request& r) {
  return r.ingress_id < 0 ? -1 : static_cast<int>(r.id / 512);
}
inline int mc_txn_beats_of(const Request& r) {
  return r.ingress_id < 0 ? -1 : static_cast<int>(r.id % 512) + 1;
}

// A pair is 2 * bank + direction, direction 1 = write.
inline int mc_pair_of(int bank, bool dir) {
  return 2 * bank + (dir ? 1 : 0);
}

// The parts of the core a store reads. The references outlive the store: the controller owns both.
struct McStoreEnv {
  DRAMDevice& device;
  ReqBuffer& rd;
  ReqBuffer& wr;
  const Clk_t& clk;
  int slot_ticks;   // CK per main command slot
  int row_level;    // the Row index in an address vector
  int num_banks;
  std::function<bool()> dbg;   // print this tick
};

class McStore {
 public:
  explicit McStore(McStoreEnv env) : m_env(std::move(env)) {
  }
  virtual ~McStore() = default;

  // The host offers a beat (its address already mapped). True = accepted, stamped with the clock and `id`.
  virtual bool offer(Request& req, int64_t id) = 0;
  // Once per main slot, before the scheduler looks: accepted beats whose latency has passed become visible.
  virtual void slot_begin() = 0;
  // Beats accepted and not yet in the buffer.
  virtual size_t staged(int dir) const = 0;
  // The heads the scheduler may pick, and the oldest entry of each pair (the same unless the store reorders).
  virtual void build_heads(std::vector<McHead>& heads, std::vector<McHead>& oldest) = 0;
  // An entry of `bank` left the buffer this tick (its final column was issued); `req` is that entry.
  virtual void note_pop(int dir, int bank, const Request& req) = 0;
  virtual void register_stats(Stats& stats) = 0;

 protected:
  McStoreEnv m_env;
  ReqBuffer& buffer(int dir) {
    return dir ? m_env.wr : m_env.rd;
  }
  int row_of(const Request& r) const {
    return r.addr_vec[m_env.row_level];
  }
};

}  // namespace Ramulator

#endif  // RAMULATOR_CONTROLLER_IMPL_MC_STORE_H

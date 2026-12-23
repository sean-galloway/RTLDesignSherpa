#ifndef RAMULATOR_CONTROLLER_IMPL_RECORD_FIFO_STORE_H
#define RAMULATOR_CONTROLLER_IMPL_RECORD_FIFO_STORE_H

#include <deque>
#include <unordered_map>
#include <utility>
#include <vector>

#include "ramulator/controller/impl/mc_store.h"

namespace Ramulator {

// The record FIFO store: rhyolite's storage plane (memory-controllers MC-052, modelled under MC-053 step 2).
// The structure is projects/components/mem-ctrl-ip/docs/rhyolite_uarch_proposal.md section 2; there is no RTL yet,
// so read its results against granite's (GraniteSKU), not as absolute MB/s.
//
//   * A RECORD is one AXI burst (the trace's <txn>, mc_store.h), split where it crosses a bank or row (the
//     intake's page split: under the bank_interleave map a BL8 burst is two records). The trace must carry the
//     AXI identity: a beat without it is an error here. At acceptance a beat's ingress_id becomes its record's
//     key (keys increase in acceptance order: the age the same-id gate compares).
//   * Stage 1, the transaction pool (PARE's TXS): rec_pool records per direction. A burst's first beat is
//     accepted only with a pool slot free (a retired record's slot is offered pool_gate_lag slots after it
//     retires) and every beat only with room in the beat buffer (read_buffer_size / write_buffer_size). A beat
//     lands admit_lag slots after its acceptance, as granite's.
//   * Once per main slot and direction, a round-robin scan over the pool slots from a pointer moves ONE record
//     with a landed beat into its bank's stage-2 pair, if the pair holds fewer than pair_depth records. The
//     pointer moves past a grant. The scan is not age-ordered, so two records of one bank may enter their pair
//     out of arrival order (the proposal's choice 2, as PARE).
//   * The MS-PARE guard (guard = true): a record whose row differs from its pair's tail record may enter only
//     an empty pair; a record of the tail's row may take the next place. The scan looks at every slot in one
//     slot (the proposal's choice 1(a), the parallel compare); choice 1(b), one record tested per cycle, is
//     scan_per_slot = 1.
//   * Stage 2, the per-bank pairs: the head of a pair is its front record's oldest landed beat; the entry behind
//     it is the record's next beat (same row) or the second record's first (the stored same-row bit). A record
//     is entered into the pair at slot t and is the pair's head from slot t + pair_lag. A record retires when
//     its last beat's final column issues; the next record of the pair becomes the head.
//   * The same-id gate (sid_gate), at the pair's ENTRY as the proposal's section 3 places it: a READ record
//     may move into its pair only when every older live read record of its AXI id is already in that pair,
//     ahead of it (a pair issues in order; a record retires at its last column). A paired record is never
//     gated, and a one-id stream that stays in a bank still fills its pair. Writes carry no gate (their B order is a release
//     queue). The record CAM's gate (A) -- the gate at column issue, rows free -- does not carry over: with
//     2-record pairs it deadlocks (a younger same-id record holds a pair place while the older one it waits on
//     cannot enter its own full pair; the model found it on random_bl8 at 60 bursts, 2026-12-22) when the scan
//     may pair a younger same-id record before an older one.
//   * sid_col: the gate at the COLUMN, as pumice's COLOK and the Micro Architect's 2026-12-10 ruling (the
//     scheduler issues same-id reads in AR order; R returns in issue order through mc_rec_rd_return). Entry
//     keeps one rule: a read record enters a pair only once every older live record of its id is in a pair
//     (any bank's). A paired read record then issues no column while an older one of its id is live; its
//     ACT / PRE are free. No deadlock: the earliest-entered unissued read record heads its pair (everything
//     ahead of it entered earlier) and is never gated (an older same-id record entered earlier still).
//   * stall_slots: a run with entries buffered and no beat retiring for that many slots is a deadlock; the
//     store throws rather than spin (0 = off).
//   * A write beat is a head wr_fill_lag slots after it lands (its data fill), as granite's.
struct RecordFifoStoreConfig {
  int rec_pool = 16;
  int pair_depth = 2;
  bool guard = false;
  bool sid_gate = true;
  bool cam = false;        // pumice's record store: every landed record a candidate of its bank (no pair cap, no scan), the
                           //   oldest row hit first (MC_LU_ROW_HIT), the younger same-row records behind it
  bool sid_col = false;    // the gate at the column (pumice's COLOK) instead of at the pair's entry
  bool gsoon = false;      // with sid_col: the gate-soon early request (pumice's mc_rec_rd_cam r_gsoon)
  int scan_per_slot = 0;   // records the scan may test per slot (0 = all of them)
  int pair_lag = 1;        // slots from a record's move into its pair to its first appearance as the head
  int admit_lag = 1;
  int pool_gate_lag = 2;
  int wr_fill_lag = 2;
  int stall_slots = 200000;
};

class RecordFifoStore final : public McStore {
 public:
  RecordFifoStore(McStoreEnv env, const RecordFifoStoreConfig& cfg);

  bool offer(Request& req, int64_t id) override;
  void slot_begin() override;
  size_t staged(int dir) const override { return m_staged[dir].size(); }
  void build_heads(std::vector<McHead>& heads, std::vector<McHead>& oldest) override;
  void note_pop(int dir, int bank, const Request& req) override;
  void register_stats(Stats& stats) override;

 private:
  struct Rec {
    int txn = -1;         // the record's key
    int axi_id = -1;
    int beats = 0;        // its beat count, final once closed
    bool closed = false;  // its burst has moved past it or ended
    int accepted = 0;     // beats accepted so far
    int done = 0;         // beats whose final column issued
    int bank = -1;
    int row = -1;
    int slot = -1;        // its pool slot
    bool in_pair = false;
    Clk_t paired_clk = 0;
  };
  struct Staged { Clk_t ready; Request req; };
  // a burst still arriving: its id, length, beats accepted and its open record's key
  struct Txn { int axi_id; int beats; int accepted; int key; };
  std::unordered_map<int, Txn> m_txns[2];
  int m_next_key = 0;

  RecordFifoStoreConfig m_cfg;
  std::unordered_map<int, Rec> m_recs[2];              // live records by serial
  std::vector<int> m_slot_txn[2];                      // pool slot -> serial, -1 = free
  std::vector<std::deque<int>> m_pair[2];              // per bank, serials in pair order
  int m_ptr[2] = {0, 0};
  std::deque<Staged> m_staged[2];
  std::deque<Clk_t> m_rec_frees[2];                    // retirements the pool gate has not seen yet
  std::deque<Clk_t> m_beat_pops[2];                    // beat pops the buffer gate has not seen yet

  size_t s_moves = 0;
  size_t s_guard_blocks = 0;     // scans in which the guard kept at least one record out of a non-empty pair
  size_t s_col_gated = 0;       // read heads whose column the column gate held (slots x pairs)
  size_t s_gsoon = 0;           // ... of which shown as a gate-soon request (slots x pairs)
  size_t s_sid_gated = 0;        // scans in which the same-id gate kept at least one read record out of its pair
  Clk_t m_last_pop = 0;
  size_t s_pool_refused = 0;     // first beats refused for want of a pool slot

  int hidden(const std::deque<Clk_t>& log) const;
  bool sid_blocked(const Rec& r) const;
  bool col_gated(const Rec& r) const;
  // mc_rec_rd_cam's gate-soon hint: bursts of older live same-id read records not yet issued are 1 or 2, and every
  // one of those records is a row hit (its next landed beat decodes to a column), mc_bank_head_records gsoon
  template <class FirstMap> bool gate_soon(const Rec& r, const FirstMap& first) const;
  void move_one(int d);
  void retire(int d, int txn);
  void close_rec(int d, int key);
};

}  // namespace Ramulator

#endif  // RAMULATOR_CONTROLLER_IMPL_RECORD_FIFO_STORE_H

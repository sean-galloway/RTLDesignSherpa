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
  int bank_depth = 0;         // BANK_FIFO_DEPTH: entries one bank queue holds, in either direction (0 = pool-bound only, granite's model; MC-066: diorite / gabbro 8). Counted into cap_refused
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
  // q_any (MC-051, 2026-12-31): the num_queues queues carry no tag; each entry stores its bank. A beat joins the queue
  //   that already holds its bank (same-bank order; so no bank is ever in two queues), else the shortest queue (the
  //   lowest on a tie), and is never refused for a queue. Only a queue's FRONT entry is a head, on its bank's pair;
  //   the entry behind it counts as behind only when it is for the same bank (else the pair has no next head).
  bool q_any = false;
  // q_prep: with q_any, the entry right behind a front, when for another bank, may also issue its ACT / PRE (never its
  //   column): the bank is opened under the burst ahead of it
  bool q_prep = false;
  // the read same-id gate at the column (needs the AXI identity in the trace): a read head whose AXI id has an older
  //   read in another queue is shown gated (ACT / PRE free, no column), so same-id reads issue in AR order and the
  //   return path may release in issue order (ret_mode 3, aplite's plain read FIFO)
  bool sid_gate = false;
  // sid_soon (MC-059): with the gate, a gated column head is REQUESTED only when at most this many older reads of
  //   its id are still queued in other banks; 0 = every gated head requests (the gate as first modelled)
  int sid_soon = 0;
  // sid_soon_all: the sid_soon hide covers the head's ACT / PRE too (the bank is not opened for a read whose column
  //   is more than sid_soon reads from its turn), not only its column
  bool sid_soon_all = false;
  // sid_soon_col (after pumice's gate-soon rule, mc_rec_rd_cam r_gsoon): the gated column head requests only while,
  //   as well, the FRONT read of its id (the oldest still queued) is the head of its own bank queue and at its
  //   column; a front still waiting on a PRE / ACT keeps the gated columns unrequested, so its row command wins
  bool sid_soon_col = false;
  // ar_gate (MC-051 RTL, 2026-12-24): the read column gate counts EVERY older read in another queue, whatever its id:
  //   read columns issue in AR order across the queues (ACT / PRE free), so R leaves in AR order and the AR-order
  //   intake FIFO and the narrow pack stay as they are. Implies the gate (sid_gate need not be set)
  bool ar_gate = false;
  // ar_hide (MC-051 RTL, 2026-12-24): as ar_gate, but the out-of-turn read head is HIDDEN from the pick (no ACT /
  //   PRE either): granite's pick runs GATED_ROW only on a post-edge store, so the RTL on the lagged bank FIFO store
  //   can gate a read queue only by withholding its records. Implies ar_gate
  bool ar_hide = false;
  // has_age (memory-controllers MC-058, 2026-12-25): the pool age of mc_bank_fifo_store HAS_AGE / gaxi_age_fifo_sync.
  //   ONE rank space over both directions' queues: a landing entry's age is 0 into an empty pool, else the largest
  //   live age + 1; every column issued (either direction: the RTL's w_age_dec = write commit or read issue) steps
  //   every live age toward 0. A head at age 0 counts its slots there (r_rq_wait / r_wq_wait, cleared when the head
  //   changes or leaves age 0) and is aged once it has waited age_thresh - 1 slots (1 = the moment it is at 0).
  //   false = granite as built (HAS_AGE 0)
  bool has_age = false;
  int age_thresh = 1;
  // starve_thresh (MC-058): the RTL lifts the PRE courtesy (a miss holds its close while the other direction hits
  //   the open row) on the same age_exceed flag the tie-break reads (0 = that, the RTL). N > 0 = lifted only once
  //   the age-0 head has waited N - 1 slots there; -1 = never lifted (no starvation bound).
  int starve_thresh = 0;
  // rec_entries (the one-AXI4-plane question, 2026-12-27): a queue entry is a RECORD -- one page chunk of an AR / AW
  //   carrying a count of DRAM bursts, as mc_axi4_rec_plane makes them -- in place of one entry per DRAM burst
  //   (mc_axi4_plane). Needs the AXI identity in the trace. What changes, and nothing else:
  //     * the pool (read_buffer_size / write_buffer_size) and bank_cap_mixed count RECORDS; a pool slot and its
  //       bank-cap room are freed (after the same gate lags) when the record's LAST burst issues, and both are
  //       checked only where a record opens (a burst that moves to another bank or row opens a new one);
  //     * a record's later bursts need no pool slot. A WRITE burst needs a write-data slot (rec_wr_slots, freed
  //       pool_gate_lag slots after its column); a READ burst needs nothing here (the record counts; the read
  //       return ring's tickets, taken at the AR, are the bound);
  //     * the head record knows its own count: behind_same_row is true while it has a burst left (rec_more),
  //       whether or not that burst has landed and with no behind_lag; once it is on its last burst the entry
  //       behind is the next record's, as before;
  //     * the pool age is per record: stamped when the record's first burst lands, every live age steps toward 0
  //       when a record RETIRES (a queue pop), and the age-0 wait counter runs across the record's bursts.
  //   The queue order, the per-burst landing (admit_lag), the write fill (wr_fill_lag) and the issue of one burst
  //   per column from the head are as before. Not modelled with num_queues, peek_depth > 1 or the read gates.
  bool rec_entries = false;
  // rec_wait_burst: with rec_entries, the age-0 wait counter restarts at every burst the head record issues (the
  //   record's update counts as a head change, so age_thresh waits per burst as in the entry-per-burst store);
  //   false = it runs across the record's bursts (a record at age 0 for age_thresh - 1 slots stays aged to its end)
  bool rec_wait_burst = false;
  int rec_wr_slots = 0;    // write-data burst slots per direction with rec_entries (0 = write_buffer_size, the data
                           //   storage of the entry-per-burst store)
};

class BankFifoStore final : public McStore {
 public:
  BankFifoStore(McStoreEnv env, const BankFifoStoreConfig& cfg);

  bool offer(Request& req, int64_t id) override;
  void slot_begin() override;
  size_t staged(int dir) const override { return m_staged[dir].size(); }
  void build_heads(std::vector<McHead>& heads, std::vector<McHead>& oldest) override;
  void note_pop(int dir, int bank, const Request& req) override {
    if (m_cfg.rec_entries) { rec_note_pop(dir, req); return; }
    if (m_cfg.q_any && (req.type_id == Request::Type::Read || req.type_id == Request::Type::Write)) m_qof[dir].erase(req.id);
    m_pops[dir].push_back({m_env.clk, bank});
    if (dir == 0) m_axi.erase(req.id);
    age_retire(dir, req);
  }
  void register_stats(Stats& stats) override {
    stats.add("sku_cap_refused", s_cap_refused);
    stats.add("sku_q_refused", s_q_refused);
    stats.add("sku_sid_gated", s_sid_gated);
    stats.add("sku_prep_heads", s_prep_heads);
    stats.add("sku_aged_heads", s_aged_heads);
    stats.add("sku_rec_opened", s_rec_opened);
    stats.add("sku_rec_pool_refused", s_rec_pool_refused);
    stats.add("sku_rec_wslot_refused", s_rec_wslot_refused);
  }

 private:
  BankFifoStoreConfig m_cfg;
  size_t s_cap_refused = 0;
  size_t s_q_refused = 0;    // offers refused because every queue of the direction is bound to another bank
  size_t s_sid_gated = 0;    // slots x read heads shown gated by the same-id gate
  std::unordered_map<int64_t, int> m_axi;   // a live read's AXI id by its sequence id (offer() overwrites req.id)
  // ---- untagged queues (q_any) ----
  std::unordered_map<int64_t, int> m_qof[2];   // a live entry's queue by its sequence id
  size_t s_prep_heads = 0;                     // slots x behind entries shown for their row command (q_prep)
  int any_queue(int d, int bank);
  std::vector<decltype(McHead{}.it)> m_behind; // the direction's behind entries for another bank (build_any_heads)
  void build_any_heads(int d, ReqBuffer& buf, std::vector<McHead>& oldest);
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
  // ---- the pool age (has_age) ----
  size_t s_aged_heads = 0;                   // slots x heads shown aged
  std::unordered_map<int64_t, int> m_age;    // a live entry's pool age by age_key
  std::vector<int64_t> m_wait_key;           // [pair] the head the wait counter counts for (-1 none)
  std::vector<int> m_wait;                   // [pair] slots that head has sat at age 0
  static int64_t age_key(int dir, int64_t id) { return 2 * id + dir; }
  void age_stamp(int dir, const Request& req);
  void age_retire(int dir, const Request& req);
  // ---- the record entries (rec_entries) ----
  struct Rec {
    int key = -1;         // unique over both directions, increasing in opening order
    int bank = -1;
    int row = -1;
    int accepted = 0;     // bursts accepted so far
    int done = 0;         // bursts whose column issued
    int beats = 0;        // its burst count, final once closed
    bool closed = false;  // its AXI burst has moved past it or ended
    bool landed = false;  // its first burst is in the queue (the age is stamped then)
  };
  struct Txn { int beats; int accepted; int key; };   // an AXI burst still arriving and its open record (-1 none)
  std::unordered_map<int, Rec> m_recs[2];
  std::unordered_map<int, Txn> m_txns[2];
  int m_next_key = 0;
  size_t m_pool[2] = {0, 0};                  // records per direction (the buffer sizes as configured)
  std::deque<Clk_t> m_beat_pops[2];           // burst pops the write-data gate has not seen yet
  size_t s_rec_opened = 0;
  size_t s_rec_pool_refused = 0;              // record openings refused for want of a pool slot
  size_t s_rec_wslot_refused = 0;             // write bursts refused for want of a write-data slot
  bool rec_offer(Request& req, int64_t id);
  void rec_note_pop(int dir, const Request& req);
  void rec_close(int d, int key);
  void rec_retire(int d, int key);
  void rec_land(int d, const Request& req);
  int beat_pops_hidden(int d) const;
  // the pool age's key of an entry: the record with rec_entries, else the burst
  int64_t age_key_of(int dir, const Request& req) const {
    return m_cfg.rec_entries ? static_cast<int64_t>(req.ingress_id) : age_key(dir, req.id);
  }
};

}  // namespace Ramulator

#endif  // RAMULATOR_CONTROLLER_IMPL_BANK_FIFO_STORE_H

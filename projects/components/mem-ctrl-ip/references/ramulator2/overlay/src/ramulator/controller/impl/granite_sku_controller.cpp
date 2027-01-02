#include "ramulator/base/param.h"
#include "ramulator/controller/impl/bank_fifo_store.h"
#include "ramulator/controller/impl/bank_pick_controller.h"

namespace Ramulator {

// The granite FPGA SKU as a Ramulator controller (memory-controllers MC-018,
// the pick pipeline MC-021).
//
// Not a policy: the shape of granite_core at 225094132 / 593fb5331 -- the
// bank-FIFO store under the bank-pick core (mc_bank_fifo_store + mc_cmd_arb_bank)
// -- as far as a cycle-approximate model can carry it. Every term below names
// the RTL term it stands for; the write-up lists the ones it does not carry.
//
//   * storage plane     bank_fifo_store.h       (mc_bank_fifo_store)
//   * scheduling plane  bank_pick_controller.h  (mc_cmd_arb_bank)
//   * everything else   mc_plane_controller.h   (timers, refresh, page policy, command issue)
//
// Each file documents the RTL terms it carries. The defaults of every knob are the SKU's.
//
//   * Not carried (the error bars): the pop shadow (the fire reads the live
//     head, which is the shadow's effect), the write-data fill and the sink
//     back-pressure (the read return ring is the core's, ret_mode 1, since 2026-12-22), the age overlay off by default (HAS_AGE 0 on
//     the SKU; has_age / age_thresh / age_top carry it since MC-058, 2026-12-25), the hybrid page predictor of the board's
//     `defaults` (modelled as open_page), per-bank refresh PREs, the AXI
//     combiner, and the host path latency.
class GraniteSKUController final : public BankPickController {
  RAMULATOR_REGISTER_IMPLEMENTATION_DERIVED(IController, GraniteSKUController, BankPickController, "GraniteSKU")

 public:
  void init() override {
    BankPickController::init();
    // codegen reads the parameters off these lines, so each is parsed into a plain local
    int bank_cap_mixed;
    int bank_depth;
    bool cap_per_beat;
    int admit_lag;
    int behind_lag;
    int pool_gate_lag;
    int cap_gate_lag;
    int wr_fill_lag;
    int peek_depth;
    int num_queues;
    bool q_any;
    bool q_prep;
    bool sid_gate;
    int sid_soon;
    bool sid_soon_all;
    bool sid_soon_col;
    bool ar_gate;
    bool ar_hide;
    bool has_age;
    int age_thresh;
    int starve_thresh;
    bool rec_entries;
    int rec_wr_slots;
    bool rec_wait_burst;
    RAMULATOR_PARSE_PARAM(bank_cap_mixed, int, "bank_cap_mixed").default_val(6);
    RAMULATOR_PARSE_PARAM(bank_depth, int, "bank_depth").default_val(0);
    RAMULATOR_PARSE_PARAM(cap_per_beat, bool, "cap_per_beat").default_val(true);
    RAMULATOR_PARSE_PARAM(admit_lag, int, "admit_lag").default_val(1);
    RAMULATOR_PARSE_PARAM(behind_lag, int, "behind_lag").default_val(0);
    RAMULATOR_PARSE_PARAM(pool_gate_lag, int, "pool_gate_lag").default_val(2);
    RAMULATOR_PARSE_PARAM(cap_gate_lag, int, "cap_gate_lag").default_val(1);
    RAMULATOR_PARSE_PARAM(wr_fill_lag, int, "wr_fill_lag").default_val(2);
    RAMULATOR_PARSE_PARAM(peek_depth, int, "peek_depth").default_val(1);
    RAMULATOR_PARSE_PARAM(num_queues, int, "num_queues").default_val(0);
    RAMULATOR_PARSE_PARAM(q_any, bool, "q_any").default_val(false);
    RAMULATOR_PARSE_PARAM(q_prep, bool, "q_prep").default_val(false);
    RAMULATOR_PARSE_PARAM(sid_gate, bool, "sid_gate").default_val(false);
    RAMULATOR_PARSE_PARAM(sid_soon, int, "sid_soon").default_val(0);
    RAMULATOR_PARSE_PARAM(sid_soon_all, bool, "sid_soon_all").default_val(false);
    RAMULATOR_PARSE_PARAM(sid_soon_col, bool, "sid_soon_col").default_val(false);
    RAMULATOR_PARSE_PARAM(ar_gate, bool, "ar_gate").default_val(false);
    RAMULATOR_PARSE_PARAM(ar_hide, bool, "ar_hide").default_val(false);
    RAMULATOR_PARSE_PARAM(has_age, bool, "has_age").default_val(false);
    RAMULATOR_PARSE_PARAM(age_thresh, int, "age_thresh").default_val(1);
    RAMULATOR_PARSE_PARAM(starve_thresh, int, "starve_thresh").default_val(0);
    RAMULATOR_PARSE_PARAM(rec_entries, bool, "rec_entries").default_val(false);
    RAMULATOR_PARSE_PARAM(rec_wr_slots, int, "rec_wr_slots").default_val(0);
    RAMULATOR_PARSE_PARAM(rec_wait_burst, bool, "rec_wait_burst").default_val(false);
    BankFifoStoreConfig cfg;
    cfg.bank_cap_mixed = bank_cap_mixed;
    cfg.bank_depth = bank_depth;
    cfg.cap_per_beat = cap_per_beat;
    cfg.admit_lag = admit_lag;
    cfg.behind_lag = behind_lag;
    cfg.pool_gate_lag = pool_gate_lag;
    cfg.cap_gate_lag = cap_gate_lag;
    cfg.wr_fill_lag = wr_fill_lag;
    cfg.peek_depth = peek_depth;
    cfg.num_queues = num_queues;
    cfg.q_any = q_any;
    cfg.q_prep = q_prep;
    cfg.sid_gate = sid_gate;
    cfg.sid_soon = sid_soon;
    cfg.sid_soon_all = sid_soon_all;
    cfg.sid_soon_col = sid_soon_col;
    cfg.ar_gate = ar_gate || ar_hide;
    cfg.ar_hide = ar_hide;
    cfg.has_age = has_age;
    cfg.age_thresh = age_thresh;
    cfg.starve_thresh = starve_thresh;
    cfg.rec_entries = rec_entries;
    cfg.rec_wr_slots = rec_wr_slots;
    cfg.rec_wait_burst = rec_wait_burst;
    m_store = std::make_unique<BankFifoStore>(store_env(), cfg);
  }

 protected:
  const char* model_name() const override { return "GraniteSKU"; }
};

}  // namespace Ramulator

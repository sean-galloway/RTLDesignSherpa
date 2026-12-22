#include "ramulator/base/param.h"
#include "ramulator/controller/impl/bank_pick_controller.h"
#include "ramulator/controller/impl/record_fifo_store.h"

namespace Ramulator {

// rhyolite, the DDR2 PARE / MS-PARE research build, as a Ramulator controller (memory-controllers MC-052,
// modelled under MC-053 step 2): the record FIFO store (record_fifo_store.h) under granite's BANK_PICK scheduler
// and core, so a run against GraniteSKU at the same knobs differs only in the storage plane.
//
//   * guard false = the PARE point (records, no row search); guard true = MS-PARE.
//   * No RTL exists yet: compare deltas against GraniteSKU, not absolute MB/s.
//   * The trace must carry the AXI identity (char_model: a config with axi_ids).
class RhyoliteController final : public BankPickController {
  RAMULATOR_REGISTER_IMPLEMENTATION_DERIVED(IController, RhyoliteController, BankPickController, "Rhyolite")

 public:
  void init() override {
    BankPickController::init();
    // codegen reads the parameters off these lines, so each is parsed into a plain local
    int rec_pool;
    int pair_depth;
    bool guard;
    bool sid_gate;
    bool sid_col;
    int scan_per_slot;
    int pair_lag;
    int admit_lag;
    int pool_gate_lag;
    int wr_fill_lag;
    RAMULATOR_PARSE_PARAM(rec_pool, int, "rec_pool").default_val(16);
    RAMULATOR_PARSE_PARAM(pair_depth, int, "pair_depth").default_val(2);
    RAMULATOR_PARSE_PARAM(guard, bool, "guard").default_val(false);
    RAMULATOR_PARSE_PARAM(sid_gate, bool, "sid_gate").default_val(true);
    RAMULATOR_PARSE_PARAM(sid_col, bool, "sid_col").default_val(false);
    RAMULATOR_PARSE_PARAM(scan_per_slot, int, "scan_per_slot").default_val(0);
    RAMULATOR_PARSE_PARAM(pair_lag, int, "pair_lag").default_val(1);
    RAMULATOR_PARSE_PARAM(admit_lag, int, "admit_lag").default_val(1);
    RAMULATOR_PARSE_PARAM(pool_gate_lag, int, "pool_gate_lag").default_val(2);
    RAMULATOR_PARSE_PARAM(wr_fill_lag, int, "wr_fill_lag").default_val(2);
    RecordFifoStoreConfig cfg;
    cfg.rec_pool = rec_pool;
    cfg.pair_depth = pair_depth;
    cfg.guard = guard;
    cfg.sid_gate = sid_gate;
    cfg.sid_col = sid_col;
    cfg.scan_per_slot = scan_per_slot;
    cfg.pair_lag = pair_lag;
    cfg.admit_lag = admit_lag;
    cfg.pool_gate_lag = pool_gate_lag;
    cfg.wr_fill_lag = wr_fill_lag;
    m_store = std::make_unique<RecordFifoStore>(store_env(), cfg);
  }

 protected:
  const char* model_name() const override { return "Rhyolite"; }
};

}  // namespace Ramulator

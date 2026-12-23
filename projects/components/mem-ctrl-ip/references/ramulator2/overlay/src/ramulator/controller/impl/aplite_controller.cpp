#include "ramulator/base/param.h"
#include "ramulator/controller/impl/bank_pick_controller.h"
#include "ramulator/controller/impl/dir_fifo_store.h"

namespace Ramulator {

// aplite, the DDR2 budget build, as a Ramulator controller (memory-controllers MC-051, modelled under MC-053
// step 3): the direction FIFO store (dir_fifo_store.h) under granite's BANK_PICK scheduler and core. With one
// head per direction the pick is a read / write pick with granite's timing gates, so a run against GraniteSKU
// at the same knobs differs only in the storage plane.
//
//   * lookahead 0 = the baseline (one live beat per direction); > 0 prices a bank-prepare window behind it.
//   * lane: the row lane is a scheduler option; the budget scheduler is expected to drop it (char_model prices
//     both).
//   * No RTL exists yet: compare deltas against GraniteSKU, not absolute MB/s.
class ApliteController final : public BankPickController {
  RAMULATOR_REGISTER_IMPLEMENTATION_DERIVED(IController, ApliteController, BankPickController, "Aplite")

 public:
  void init() override {
    BankPickController::init();
    // codegen reads the parameters off these lines, so each is parsed into a plain local
    int admit_lag;
    int pool_gate_lag;
    int wr_fill_lag;
    int lookahead;
    int la_max;
    int la_skip_open;
    RAMULATOR_PARSE_PARAM(admit_lag, int, "admit_lag").default_val(1);
    RAMULATOR_PARSE_PARAM(pool_gate_lag, int, "pool_gate_lag").default_val(2);
    RAMULATOR_PARSE_PARAM(wr_fill_lag, int, "wr_fill_lag").default_val(2);
    RAMULATOR_PARSE_PARAM(lookahead, int, "lookahead").default_val(0);
    RAMULATOR_PARSE_PARAM(la_max, int, "la_max").default_val(0);
    RAMULATOR_PARSE_PARAM(la_skip_open, int, "la_skip_open").default_val(0);
    DirFifoStoreConfig cfg;
    cfg.admit_lag = admit_lag;
    cfg.pool_gate_lag = pool_gate_lag;
    cfg.wr_fill_lag = wr_fill_lag;
    cfg.lookahead = lookahead;
    cfg.la_max = la_max;
    cfg.la_skip_open = la_skip_open != 0;
    m_store = std::make_unique<DirFifoStore>(store_env(), cfg);
  }

 protected:
  const char* model_name() const override { return "Aplite"; }
};

}  // namespace Ramulator

#include "ramulator/base/param.h"
#include "ramulator/controller/impl/bank_pick_controller.h"
#include "ramulator/controller/impl/record_fifo_store.h"

namespace Ramulator {

// pumice, the DDR2 research build, as a Ramulator controller (memory-controllers MC-053 step 4): the record store
// (mc_axi4_rec_plane, common-ip/docs/mc_record_store.md) under BANK_PICK and the shared core.
//
//   * The store is the record FIFO store in its CAM mode (record_fifo_store.h `cam`): one record per page chunk
//     of an AR / AW, rec_pool records per direction, every landed record a candidate of its bank, the oldest row
//     hit first (MC_LU_ROW_HIT), the read same-id gate at the column (COLOK; ACT / PRE free).
//   * R returns in issue order (mc_rec_rd_return): ret_mode 3. The record lock is the scheduler's rec_lock.
//   * The write data pool is write_buffer_size burst slots (N_SRAM_SLOTS); W back-pressures when it is full.
//   * Not carried: the gate-soon hint, the streak cap (HAS_STREAK_CAP, off in the board build), REC_FAIR_AGE.
class PumiceController final : public BankPickController {
  RAMULATOR_REGISTER_IMPLEMENTATION_DERIVED(IController, PumiceController, BankPickController, "Pumice")

 public:
  void init() override {
    BankPickController::init();
    // codegen reads the parameters off these lines, so each is parsed into a plain local
    int rec_pool;
    int pair_lag;
    int admit_lag;
    int pool_gate_lag;
    int wr_fill_lag;
    bool gsoon;
    RAMULATOR_PARSE_PARAM(rec_pool, int, "rec_pool").default_val(16);
    RAMULATOR_PARSE_PARAM(pair_lag, int, "pair_lag").default_val(1);
    RAMULATOR_PARSE_PARAM(admit_lag, int, "admit_lag").default_val(1);
    RAMULATOR_PARSE_PARAM(pool_gate_lag, int, "pool_gate_lag").default_val(2);
    RAMULATOR_PARSE_PARAM(wr_fill_lag, int, "wr_fill_lag").default_val(2);
    RAMULATOR_PARSE_PARAM(gsoon, bool, "gsoon").default_val(true);
    RecordFifoStoreConfig cfg;
    cfg.rec_pool = rec_pool;
    cfg.cam = true;
    cfg.sid_gate = true;
    cfg.sid_col = true;
    cfg.gsoon = gsoon;
    cfg.pair_lag = pair_lag;
    cfg.admit_lag = admit_lag;
    cfg.pool_gate_lag = pool_gate_lag;
    cfg.wr_fill_lag = wr_fill_lag;
    m_store = std::make_unique<RecordFifoStore>(store_env(), cfg);
  }

 protected:
  const char* model_name() const override { return "Pumice"; }
};

}  // namespace Ramulator

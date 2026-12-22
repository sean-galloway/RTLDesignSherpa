# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""pumice_top: LPDDR2 DQ calibration on BANK_PICK (memory-controllers
BUG-015, BUG-017).

BUG-015: BANK_PICK's maintenance grant required ``maint_busy_i`` low, but the
DQ-calibration sequencer (mc_lpddr2_dq_cal) is itself the source of
``maint_busy_i`` from CAL_WAIT_GRANT32 on: the MRR for MR32 was never granted
and every demand ACT stayed blocked until software aborted the calibration.

BUG-017: CAL_CTRL.cal_start / cal_abort were wired from the PeakRDL swmod
strobe, so every byte-strobed write of CAL_CTRL started AND aborted a
calibration whatever was written (a bus host's cal_start write did nothing,
a ZQ-enable write aborted a running calibration).

Built with HAS_LPDDR2 1 (pumice_top's default), memtype LPDDR2, BANK_PICK
(SCHED_CORE 1, the default). The scenarios and checks live in
``tbclasses/lpddr2_cal_checks.py`` (shared with granite):

* ``cal_idle``    -- one calibration on an idle controller, then traffic.
* ``cal_traffic`` -- the calibration is started while eight AXI ids write and
  read across every bank; every transaction completes with the right data.
* ``cal_zq``      -- periodic LPDDR2 ZQ beside repeated calibrations and
  traffic, with the maintenance-port contract checked every cycle.
* ``cal_wtr``     -- BUG-019: a calibration started right behind a write waits out
  tWTR before its MRR, however soon the banks close.
* ``cal_strobe``  -- BUG-017: byte-strobed CAL_CTRL writes act on the value
  written (a ZQ-enable write neither starts nor aborts; cal_start 1 starts
  one that completes; cal_abort 1 aborts; both read 0).
"""

import os
import random
import sys

import cocotb
import pytest
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT

_DV_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)

from tbclasses.lpddr2_cal_checks import Geometry, run_scenario  # noqa: E402
from tbclasses.pumice_top_csr_tb import PumiceTopCsrTB  # noqa: E402

_FILELIST = ("projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/"
             "dv/filelists/pumice_top_csr_tb_top.f")
DFI_RATE, DRAM_BEAT, BL = 2, 64, 8
NUM_BANKS, ROW_WIDTH, COL_WIDTH = 8, 14, 10


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_pumice_lpddr2_dq_cal(dut):
    tt = os.environ.get("TEST_TYPE", "cal_idle")
    random.seed(int(os.environ.get("SEED", "1")))
    tb = PumiceTopCsrTB(dut, dram_beat_width=DRAM_BEAT, dfi_rate=DFI_RATE,
                        dram_bl=BL, num_ranks=1, num_banks=NUM_BANKS,
                        row_width=ROW_WIDTH, col_width=COL_WIDTH, mem_type="LPDDR2")
    await tb.reset()
    tb.init_dfi_slave()
    await tb.program_defaults(page_policy=1, mem_type="LPDDR2")
    await tb.wait_for_init_done()
    tb.init_axi_masters()
    tb.set_axi_timing_profile("backtoback")
    geo = Geometry(dram_beat=DRAM_BEAT, dfi_rate=DFI_RATE, bl=BL,
                   num_banks=NUM_BANKS, col_width=COL_WIDTH)
    fails = await run_scenario(tb, dut, geo, tt)
    assert not fails, f"{len(fails)} check(s) failed:\n  " + "\n  ".join(fails[:20])


_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "FUNC").upper()
_GATE = ["cal_traffic", "cal_strobe"]
_FUNC = _GATE + ["cal_idle", "cal_zq", "cal_wtr", "zq_ref", "cal_drain"]
_PARAMS = {"GATE": _GATE, "FUNC": _FUNC, "FULL": _FUNC}.get(_LEVEL, _FUNC)


@pytest.mark.parametrize("test_type", _PARAMS)
def test_pumice_lpddr2_dq_cal(request, test_type):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "pumice_top_csr_tb_top"
    test_name = f"test_pumice_lpddr2_dq_cal_{test_type}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=_FILELIST)
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"AXI_ID_WIDTH": "8", "AXI_ADDR_WIDTH": "32", "NUM_RANKS": "1",
              "NUM_BANKS": str(NUM_BANKS), "ROW_WIDTH": str(ROW_WIDTH),
              "COL_WIDTH": str(COL_WIDTH), "DFI_RATE": str(DFI_RATE),
              "DRAM_BEAT_WIDTH": str(DRAM_BEAT), "DRAM_BL": str(BL),
              "NUM_ENTRIES": "8", "N_SRAM_SLOTS": "8"}
    env = {"DUT": dut_name, "TEST_TYPE": test_type, "TEST_LEVEL": _LEVEL,
           "COCOTB_LOG_LEVEL": "INFO",
           "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
           "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml"),
           "DFI_RATE": str(DFI_RATE), "DRAM_BEAT_WIDTH": str(DRAM_BEAT),
           "DRAM_BL": str(BL), "NUM_RANKS": "1"}
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_pumice_lpddr2_dq_cal",
        sim_build=sim_build, simulator="verilator",
        extra_env=env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw", FIELD_COMBO_VLT],
        keep_files=True, timescale="1ns/1ps")

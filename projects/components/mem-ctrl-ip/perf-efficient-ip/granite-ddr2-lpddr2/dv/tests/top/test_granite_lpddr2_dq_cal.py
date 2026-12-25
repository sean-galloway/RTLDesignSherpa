# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""granite_top_geared: LPDDR2 DQ calibration on BANK_PICK (memory-controllers
BUG-015, BUG-017), the granite side of pumice's test_pumice_lpddr2_dq_cal.py.

granite_core drives mc_cmd_arb_bank's maint_busy_i from the same training
plane as pumice (granite_core.sv: .maint_busy_i (w_cal_busy)), and
granite_top_geared wired CAL_CTRL.cal_start / cal_abort from the swmod strobe
as pumice_top did. Built at the granite_top_geared defaults (HAS_LPDDR2 1,
BANK_PICK with the record lock), memtype LPDDR2. The scenarios and checks are
pumice's (``tbclasses/lpddr2_cal_checks.py``), run against granite's own
generated regmap (registers by name).

BENCH: dv/tb/granite_top_tb_top.sv, driven by PumiceTopCsrTB with granite's
regmap swapped in (as test_granite_top_unaligned.py does).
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

_HERE = os.path.dirname(os.path.abspath(__file__))
_PUMICE_DV = os.path.abspath(os.path.join(
    _HERE, "..", "..", "..", "..", "..", "research-ip", "pumice-ddr2-lpddr2", "dv"))
if _PUMICE_DV not in sys.path:
    sys.path.insert(0, _PUMICE_DV)
_REGMAP = os.path.abspath(os.path.join(_HERE, "..", "..", "..", "regs", "generated",
                                       "granite_csr_regmap.py"))

from tbclasses.lpddr2_cal_checks import Geometry, run_scenario  # noqa: E402
from tbclasses.pumice_top_csr_tb import PumiceTopCsrTB  # noqa: E402

_FILELIST = ("projects/components/mem-ctrl-ip/perf-efficient-ip/granite-ddr2-lpddr2/"
             "dv/filelists/granite_top_tb_top.f")
DFI_RATE, DRAM_BEAT, BL = 2, 64, 8
NUM_BANKS, ROW_WIDTH, COL_WIDTH = 8, 14, 10


class GraniteTopTB(PumiceTopCsrTB):
    """PumiceTopCsrTB with granite_csr's generated regmap (resolved BY NAME)."""

    _REGMAP = None

    @classmethod
    def _load_regmap(cls):
        if cls._REGMAP is None:
            import importlib.util
            spec = importlib.util.spec_from_file_location("granite_csr_regmap", _REGMAP)
            mod = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(mod)
            cls._REGMAP = mod.top_block
        return cls._REGMAP


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_granite_lpddr2_dq_cal(dut):
    tt = os.environ.get("TEST_TYPE", "cal_traffic")
    random.seed(int(os.environ.get("SEED", "1")))
    tb = GraniteTopTB(dut, dram_beat_width=DRAM_BEAT, dfi_rate=DFI_RATE,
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
def test_granite_lpddr2_dq_cal(request, test_type):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "granite_top_tb_top"
    test_name = f"test_granite_lpddr2_dq_cal_{test_type}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=_FILELIST)
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"AXI_ID_WIDTH": "8", "AXI_ADDR_WIDTH": "32", "NUM_RANKS": "1",
              "NUM_BANKS": str(NUM_BANKS), "ROW_WIDTH": str(ROW_WIDTH),
              "COL_WIDTH": str(COL_WIDTH), "DFI_RATE": str(DFI_RATE),
              "DRAM_BEAT_WIDTH": str(DRAM_BEAT), "DRAM_BL": str(BL)}
    env = {"DUT": dut_name, "TEST_TYPE": test_type, "TEST_LEVEL": _LEVEL,
           "COCOTB_LOG_LEVEL": "INFO",
           "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
           "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml"),
           "DFI_RATE": str(DFI_RATE), "DRAM_BEAT_WIDTH": str(DRAM_BEAT),
           "DRAM_BL": str(BL), "NUM_RANKS": "1"}
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_granite_lpddr2_dq_cal",
        sim_build=sim_build, simulator="verilator",
        extra_env=env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw", FIELD_COMBO_VLT,
                      "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC"],
        keep_files=True, timescale="1ns/1ps")

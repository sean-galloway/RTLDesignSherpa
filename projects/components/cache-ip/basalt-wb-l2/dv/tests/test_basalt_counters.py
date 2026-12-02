# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""basalt counters and MonBus observer, directed (basalt TASK-001 step 2, MAS 5.1).

Each step's exact counter deltas and MonBus packets (basalt_counters_tb.py).
The 16-set / 2-way geometry, MSHR 2, VICTIM 1, LRU, fast profile.

GATE:  USE_MONITOR 1
FUNC:  + USE_MONITOR 0 (the counters unchanged, no packet)
FULL:  as FUNC
"""
import os
import random
import sys

import pytest
import cocotb
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import create_view_cmd, get_paths, get_repo_root, sim_build_path

repo_root = get_repo_root()
sys.path.insert(0, repo_root)
from projects.components.cache_ip.basalt_wb_l2.dv.tbclasses.basalt_counters_tb import (  # noqa: E402
    BasaltCountersTB,
)

FILELIST = 'projects/components/cache-ip/basalt-wb-l2/rtl/filelists/basalt_top.f'
DUT_TOP = 'basalt_top'


@cocotb.test(timeout_time=200, timeout_unit="ms")
async def cocotb_test_basalt_counters(dut):
    tb = BasaltCountersTB(dut)
    await tb.setup_clocks_and_reset()
    ok = await tb.run()
    report = tb.get_test_report()
    tb.log.info(f"Test report: {report}")
    assert ok, (f"basalt_counters: {report['mismatches']} mismatches in {report['checks']} checks; "
                f"first: {tb.errors[:3]}")


def generate_params():
    reg_level = os.environ.get('REG_LEVEL', 'FUNC').upper()
    gate = [(1, 'gate')]
    if reg_level == 'GATE':
        return gate
    return gate + [(0, 'func')]


@pytest.mark.parametrize("use_monitor, test_level", generate_params())
def test_basalt_counters(request, use_monitor, test_level):
    enable_waves = bool(int(os.environ.get('WAVES', '0')))
    module, repo_root, tests_dir, log_dir, _rtl_dict = get_paths({})
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root, filelist_path=FILELIST)

    reg_level = os.environ.get("REG_LEVEL", "FUNC").upper()
    name = f"test_basalt_counters_mon{use_monitor}_{test_level}_{reg_level}"
    os.makedirs(log_dir, exist_ok=True)
    log_path = os.path.join(log_dir, f'{name}.log')
    sim_build = sim_build_path(tests_dir, name)
    os.makedirs(sim_build, exist_ok=True)
    results_path = os.path.join(log_dir, f'results_{name}.xml')

    rtl_parameters = {'CACHE_KB': '2', 'WAYS': '2', 'MSHR_COUNT': '2', 'VICTIM_DEPTH': '1',
                      'REPL_POLICY': '0', 'AXI_ID_WIDTH': '8', 'USE_MONITOR': str(use_monitor)}
    extra_env = {
        'TRACE_FILE': f"{sim_build}/dump.fst",
        'VERILATOR_TRACE': '1' if enable_waves else '0',
        'DUT': DUT_TOP,
        'LOG_PATH': log_path,
        'COCOTB_LOG_LEVEL': 'INFO',
        'COCOTB_RESULTS_FILE': results_path,
        'SEED': os.environ.get('SEED', str(random.randint(0, 100000))),
        'TEST_LEVEL': test_level,
        'TEST_PROFILE': 'fast',
        'TEST_CACHE_KB': '2',
        'TEST_WAYS': '2',
        'TEST_MON_READY': '1.0',
        'TEST_USE_MONITOR': str(use_monitor),
    }
    compile_args = ["-Wall", "-Wno-SYNCASYNCNET", "-DUSE_ASYNC_RESET", "-Wno-UNUSED",
                    "-Wno-DECLFILENAME", "-Wno-PINCONNECTEMPTY"]
    sim_args, plus_args = [], []
    if enable_waves:
        compile_args += ["--trace-fst", "--trace-depth", "99"]
        sim_args += ["--trace", "--trace-depth", "99"]
        plus_args += ["--trace"]
    create_view_cmd(os.path.dirname(log_path), log_path, sim_build, module, name)
    run(
        python_search=[tests_dir],
        verilog_sources=verilog_sources,
        includes=includes,
        toplevel=DUT_TOP,
        module=module,
        testcase="cocotb_test_basalt_counters",
        parameters=rtl_parameters,
        sim_build=sim_build,
        extra_env=extra_env,
        waves=enable_waves,
        keep_files=True,
        compile_args=compile_args,
        sim_args=sim_args,
        plusargs=plus_args,
    )

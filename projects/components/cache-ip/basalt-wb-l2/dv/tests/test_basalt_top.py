# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""basalt_top standalone transparency test (basalt TASK-001 step 1, MAS 5.1).

Shadow-memory scoreboard on every read beat, final read-back of every
touched line, counter conservation, and every MonBus event class against
its counter, net of the drop reports (basalt_top_tb.py).

GATE:  default geometry (128 KB / 8 ways), MSHR 8, VICTIM 2, LRU, normal
FUNC:  + the formal geometry (2 KB / 2 ways: 16 sets) at MSHR {1, 2} x
         VICTIM {1, 2}, FIFO and RANDOM, stress and fast profiles, and one
         cell each whose MonBus takes 15% and 2% of cycles (drops reported
         exactly; drops past the drop counter's saturating ceiling)
FULL:  geometry {2 KB/2, 32 KB/4, 128 KB/8} x MSHR {1, 2, 8, 16} x
         VICTIM {1, 2, 4} x policy {LRU, FIFO, RANDOM} at the stress profile
"""
import os
import random
import sys
from itertools import product

import pytest
import cocotb
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import create_view_cmd, get_paths, get_repo_root, sim_build_path

repo_root = get_repo_root()
sys.path.insert(0, repo_root)
from projects.components.cache_ip.basalt_wb_l2.dv.tbclasses.basalt_top_tb import (  # noqa: E402
    BasaltTopTB,
)

FILELIST = 'projects/components/cache-ip/basalt-wb-l2/rtl/filelists/basalt_top.f'
DUT_TOP = 'basalt_top'
POLICY = {'lru': 0, 'fifo': 2, 'random': 3}


@cocotb.test(timeout_time=4000, timeout_unit="ms")
async def cocotb_test_basalt_top(dut):
    tb = BasaltTopTB(dut)
    await tb.setup_clocks_and_reset()
    ok = await tb.run()
    report = tb.get_test_report()
    tb.log.info(f"Test report: {report}")
    assert ok, (f"basalt_top: {report['mismatches']} mismatches in {report['checks']} checks; "
                f"first: {tb.errors[:3]}")


# (cache_kb, ways, mshr, victim, policy, profile, test_level, mon_ready);
# mon_ready '' is the profile's MonBus ready probability
def generate_params():
    reg_level = os.environ.get('REG_LEVEL', 'FUNC').upper()
    gate = [(128, 8, 8, 2, 'lru', 'normal', 'gate', '')]
    if reg_level == 'GATE':
        return gate
    func = gate + [(2, 2, 1, 1, 'lru', 'stress', 'func', ''),
                   (2, 2, 2, 1, 'fifo', 'stress', 'func', ''),
                   (2, 2, 2, 2, 'random', 'normal', 'func', ''),
                   (32, 4, 8, 2, 'lru', 'stress', 'func', ''),
                   (128, 8, 16, 4, 'lru', 'fast', 'func', ''),
                   # a starved MonBus: drops reported exactly (0.15), and
                   # drops past the 8-bit counter's ceiling (0.02)
                   (2, 2, 8, 2, 'lru', 'fast', 'func', '0.15'),
                   (2, 2, 8, 2, 'lru', 'fast', 'func', '0.02')]
    if reg_level == 'FUNC':
        return func
    full = [(kb, w, m, v, p, 'stress', 'full', '')
            for (kb, w), m, v, p in product(((2, 2), (32, 4), (128, 8)), (1, 2, 8, 16),
                                            (1, 2, 4), ('lru', 'fifo', 'random'))]
    return func + full


@pytest.mark.parametrize("cache_kb, ways, mshr, victim, policy, profile, test_level, mon_ready",
                         generate_params())
def test_basalt_top(request, cache_kb, ways, mshr, victim, policy, profile, test_level, mon_ready):
    enable_waves = bool(int(os.environ.get('WAVES', '0')))
    module, repo_root, tests_dir, log_dir, _rtl_dict = get_paths({})
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root, filelist_path=FILELIST)

    reg_level = os.environ.get("REG_LEVEL", "FUNC").upper()
    mon_tag = f"_mr{mon_ready.replace('.', 'p')}" if mon_ready else ''
    name = (f"test_basalt_top_k{cache_kb:03d}w{ways}_m{mshr:02d}v{victim}_{policy}_{profile}"
            f"{mon_tag}_{test_level}_{reg_level}")
    os.makedirs(log_dir, exist_ok=True)
    log_path = os.path.join(log_dir, f'{name}.log')
    sim_build = sim_build_path(tests_dir, name)
    os.makedirs(sim_build, exist_ok=True)
    results_path = os.path.join(log_dir, f'results_{name}.xml')

    rtl_parameters = {'CACHE_KB': str(cache_kb), 'WAYS': str(ways), 'MSHR_COUNT': str(mshr),
                      'VICTIM_DEPTH': str(victim), 'REPL_POLICY': str(POLICY[policy]),
                      'AXI_ID_WIDTH': '8'}
    extra_env = {
        'TRACE_FILE': f"{sim_build}/dump.fst",
        'VERILATOR_TRACE': '1' if enable_waves else '0',
        'DUT': DUT_TOP,
        'LOG_PATH': log_path,
        'COCOTB_LOG_LEVEL': 'INFO',
        'COCOTB_RESULTS_FILE': results_path,
        'SEED': os.environ.get('SEED', str(random.randint(0, 100000))),
        'TEST_LEVEL': test_level,
        'TEST_PROFILE': profile,
        'TEST_CACHE_KB': str(cache_kb),
        'TEST_WAYS': str(ways),
        'TEST_MON_READY': mon_ready,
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
        testcase="cocotb_test_basalt_top",
        parameters=rtl_parameters,
        sim_build=sim_build,
        extra_env=extra_env,
        waves=enable_waves,
        keep_files=True,
        compile_args=compile_args,
        sim_args=sim_args,
        plusargs=plus_args,
    )

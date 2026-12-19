# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""basalt cache_sim trace parity (basalt TASK-001 step 3, PRD criterion 2, MAS 5.1).

One serial request stream at MSHR_COUNT = 1; read hits and misses equal
cache_sim's exactly (basalt_parity_tb.py).

GATE:  seq_1k, LRU, 2 KB / 2 ways (16 sets)
FUNC:  + strided_8k and walk_16k x {LRU, FIFO, RANDOM} at 16 sets;
         thrash_32k, LRU, 32 KB / 4 ways
FULL:  {seq_1k, strided_8k, walk_16k, thrash_32k} x {LRU, FIFO, RANDOM}
         x {2 KB / 2, 32 KB / 4, 128 KB / 8}; mix_100k x {LRU, FIFO,
         RANDOM} at 128 KB / 8, 256 KB / 8 and 512 KB / 16
"""
import json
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
from projects.components.cache_ip.basalt_wb_l2.dv.tbclasses.basalt_parity_tb import (  # noqa: E402
    BasaltParityTB,
)
from projects.components.cache_ip.common_ip.dv.golden import cache_sim_harness as golden  # noqa: E402

FILELIST = 'projects/components/cache-ip/basalt-wb-l2/rtl/filelists/basalt_top.f'
TRACES_DIR = os.path.join(repo_root, 'projects', 'components', 'cache-ip', 'common-ip', 'dv', 'traces')
DUT_TOP = 'basalt_top'
POLICY = {'lru': 0, 'fifo': 2, 'random': 3}
# the TB's memory span must hold every trace line (byte address = word x 4):
# the largest reach 128 KB (thrash_32k) and 2.5 MB (mix_100k)
SPAN_KB = {'mix_100k': 4096}


@cocotb.test(timeout_time=20000, timeout_unit="ms")
async def cocotb_test_basalt_parity(dut):
    tb = BasaltParityTB(dut)
    await tb.setup_clocks_and_reset()
    ok = await tb.run()
    report = tb.get_test_report()
    tb.log.info(f"Test report: {report}")
    assert ok, (f"basalt_parity: {report['mismatches']} mismatches in {report['checks']} checks; "
                f"first: {tb.errors[:3]}")


# (trace, policy, cache_kb, ways, test_level)
def generate_params():
    reg_level = os.environ.get('REG_LEVEL', 'FUNC').upper()
    gate = [('seq_1k', 'lru', 2, 2, 'gate')]
    if reg_level == 'GATE':
        return gate
    func = gate + [(t, p, 2, 2, 'func') for t, p in product(('strided_8k', 'walk_16k'),
                                                             ('lru', 'fifo', 'random'))]
    func += [('thrash_32k', 'lru', 32, 4, 'func')]
    if reg_level == 'FUNC':
        return func
    full = [(t, p, kb, w, 'full')
            for t, p, (kb, w) in product(('seq_1k', 'strided_8k', 'walk_16k', 'thrash_32k'),
                                         ('lru', 'fifo', 'random'),
                                         ((2, 2), (32, 4), (128, 8)))]
    full += [('mix_100k', p, 128, 8, 'full') for p in ('lru', 'fifo', 'random')]
    full += [('mix_100k', p, kb, w, 'full') for p in ('lru', 'fifo', 'random')
             for kb, w in ((256, 8), (512, 16))]
    return func + full


@pytest.mark.parametrize("trace, policy, cache_kb, ways, test_level", generate_params())
def test_basalt_parity(request, trace, policy, cache_kb, ways, test_level):
    enable_waves = bool(int(os.environ.get('WAVES', '0')))
    module, repo_root_, tests_dir, log_dir, _rtl_dict = get_paths({})
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root_, filelist_path=FILELIST)

    reg_level = os.environ.get("REG_LEVEL", "FUNC").upper()
    name = f"test_basalt_parity_{trace}_{policy}_k{cache_kb:03d}w{ways}_{test_level}_{reg_level}"
    os.makedirs(log_dir, exist_ok=True)
    log_path = os.path.join(log_dir, f'{name}.log')
    sim_build = sim_build_path(tests_dir, name)
    os.makedirs(sim_build, exist_ok=True)
    results_path = os.path.join(log_dir, f'results_{name}.xml')

    sets = cache_kb * 1024 // (64 * ways)
    trace_path = os.path.join(TRACES_DIR, f'{trace}.txt')
    js = golden.run_golden(trace_path=trace_path, sets=sets, ways=ways, line_bytes=64,
                           policy=golden.POLICY_BY_REPL[POLICY[policy]],
                           seed=golden.REPL_SEED if policy == 'random' else 1,
                           use_extension=(policy == 'random'))

    rtl_parameters = {'CACHE_KB': str(cache_kb), 'WAYS': str(ways), 'MSHR_COUNT': '1',
                      'VICTIM_DEPTH': '2', 'REPL_POLICY': str(POLICY[policy]),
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
        'TEST_PROFILE': 'fast',
        'TEST_CACHE_KB': str(cache_kb),
        'TEST_WAYS': str(ways),
        'TEST_SPAN_KB': str(SPAN_KB.get(trace, 512)),
        'TEST_MON_READY': '1.0',
        'PARITY_TRACE': trace_path,
        'PARITY_EXPECT': json.dumps({'hits': js['totals']['hits'],
                                     'misses': js['totals']['misses'],
                                     'num_accesses': js['num_accesses']}),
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
        testcase="cocotb_test_basalt_parity",
        parameters=rtl_parameters,
        sim_build=sim_build,
        extra_env=extra_env,
        waves=enable_waves,
        keep_files=True,
        compile_args=compile_args,
        sim_args=sim_args,
        plusargs=plus_args,
    )
